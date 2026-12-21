import Curvature.Angular.Frequency.Dilation
import Curvature.Sobolev.IntegralPlancherel
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Plancherel in angular frequency

Part 9, `st:fm074-1:angular-frequency`. The two signs select the
unitary Fourier transform and its inverse. Division of the frequency
by 2π removes that factor from the phase, scaling the L² pairing and
norm by different powers. The integral formula is a continuous version
at every frequency on the common L¹ and L² domain.
-/

open Filter MeasureTheory FourierTransform
open scoped Real InnerProductSpace

noncomputable section

namespace Curvature.Angular.Frequency

open Sobolev (Domain pairing kernel)

abbrev Sign := {ε : ℝ // ε = -1 ∨ ε = 1}

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ε : Sign)

local notation "d" => Module.finrank ℝ V

def unitary : Space V ≃ₗᵢ[ℂ] Space V :=
  if ε.val = -1 then Lp.fourierTransformₗᵢ _ _ else (Lp.fourierTransformₗᵢ _ _).symm

theorem unitary_neg (h : Space V) : unitary ⟨-1,.inl rfl⟩ h = 𝓕 h := by
  rw [unitary, if_pos rfl]
  rfl

theorem unitary_pos (h : Space V) : unitary ⟨1,.inr rfl⟩ h = 𝓕⁻ h := by
  rw [unitary, if_neg (by norm_num)]
  rfl

private theorem scale_pos : 0 < 2 * π := by positivity

/-- The angular-frequency transform on Borel Lebesgue classes. -/
def transform : Space V ≃ₗ[ℂ] Space V :=
  (unitary ε).toLinearEquiv.trans (dilation scale_pos)

/-- Every representative of the unitary output gives the same class. -/
theorem transform_rep {h : Space V} {g : V → ℂ}
    (hg : ⇑(unitary ε h) =ᵐ[volume] g) :
    ⇑(transform ε h) =ᵐ[volume] fun η => g ((2 * π)⁻¹ • η) :=
  dilation_rep scale_pos hg

theorem transform_pairing (h k : Space V) :
    pairing ℂ (transform ε h) (transform ε k) = ((2 * π) ^ d : ℝ) • pairing ℂ h k := by
  refine (dilation_pairing scale_pos (unitary ε h) (unitary ε k)).trans ?_
  rw [pairing, pairing, LinearIsometryEquiv.inner_map_map]

theorem transform_norm (h : Space V) :
    ‖transform ε h‖ = (2 * π) ^ ((d : ℝ) / 2) * ‖h‖ := by
  refine (dilation_norm scale_pos (unitary ε h)).trans ?_
  rw [LinearIsometryEquiv.norm_map]

/-- Pointwise integral with phase εi times the Cartesian inner product. -/
def representative (f : V → ℂ) (η : V) : ℂ :=
  ∫ x, kernel ε.val x η • f x

theorem representative_apply (f : V → ℂ) (η : V) :
    representative ε f η = ∫ x, Complex.exp (↑(ε.val * ⟪x,η⟫_ℝ) * Complex.I) * f x := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem kernel_scale (x η : V) :
    kernel (2 * π * ε.val) x ((2 * π)⁻¹ • η) = kernel ε.val x η := by
  unfold kernel
  rw [real_inner_smul_right]
  have h : 2 * π * ε.val * ((2 * π)⁻¹ * ⟪x,η⟫_ℝ) = ε.val * ⟪x,η⟫_ℝ := by
    rw [mul_comm (2 * π) ε.val, mul_assoc ε.val, ← mul_assoc (2 * π),
      mul_inv_cancel₀ scale_pos.ne', one_mul]
  rw [h]

private theorem ordinary_rep {f : V → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    ⇑(unitary ε (h₂.toLp f)) =ᵐ[volume]
      (fun ξ => ∫ x, kernel (2 * π * ε.val) x ξ • f x) := by
  obtain ⟨hn,hp⟩ := Sobolev.integral_plancherel hf h₂
  rcases ε with ⟨_,rfl|rfl⟩
  · rw [unitary_neg]
    simpa only [mul_neg_one, neg_mul] using hn
  · rw [unitary_pos]
    simpa only [mul_one] using hp

/-- The same function represents both input classes. -/
theorem integral_plancherel {f : V → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    ⇑(transform ε (h₂.toLp f)) =ᵐ[volume] representative ε f := by
  refine (transform_rep ε (ordinary_rep ε hf h₂)).trans (.of_forall fun η => ?_)
  exact integral_congr_ae (.of_forall fun x => congrArg (· • f x) (kernel_scale ε x η))

theorem representative_bound {f : V → ℂ} (hf : Integrable f) :
    (∀ η, Integrable (fun x => kernel ε.val x η • f x)) ∧ Continuous (representative ε f) ∧
    (∀ η, ‖representative ε f η‖ ≤ lpNorm f 1 volume) ∧
      (⨆ η, ‖representative ε f η‖) ≤ lpNorm f 1 volume := by
  have hb (η : V) : ‖representative ε f η‖ ≤ lpNorm f 1 volume := by
    rw [lpNorm_one_eq_integral_norm hf.1]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_smul,Sobolev.norm_kernel,one_mul]
  refine ⟨Sobolev.integrable_kernel_smul hf _, ?_, hb, ciSup_le hb⟩
  let h₁ := (memLp_one_iff_integrable.mpr hf).toLp f
  have h₁e : ⇑h₁ =ᵐ[volume] f := (memLp_one_iff_integrable.mpr hf).coeFn_toLp
  have he (η : V) : representative ε f η =
      ∫ x, kernel (2 * π * ε.val) x ((2 * π)⁻¹ • η) • h₁ x := by
    simp_rw [kernel_scale]
    exact Sobolev.kernel_integral_congr h₁e.symm _ _
  have hs : Continuous (fun η : V => (2 * π)⁻¹ • η) :=
    by fun_prop
  obtain ⟨hn,hp⟩ := Sobolev.continuous_fourier_pair h₁
  rw [funext he]
  rcases ε with ⟨_,rfl|rfl⟩
  · simpa only [Function.comp_def, Sobolev.fourier_integral, mul_neg_one, neg_mul] using hn.comp hs
  · simpa only [Function.comp_def, Sobolev.fourierInv_integral, mul_one] using hp.comp hs

/-- The Cartesian normalization in dimension n, including both signs. -/
theorem plancherel {n : ℕ} (h k : Space (Domain n)) :
    pairing ℂ (transform ε h) (transform ε k) = ((2 * π) ^ n : ℝ) • pairing ℂ h k ∧
    ‖transform ε h‖ = (2 * π) ^ ((n : ℝ) / 2) * ‖h‖ := by
  simpa only [Domain, finrank_euclideanSpace_fin] using
    And.intro (transform_pairing ε h k) (transform_norm ε h)

end Curvature.Angular.Frequency
