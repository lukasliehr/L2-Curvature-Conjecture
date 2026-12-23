import Curvature.Coulomb.Setting

/-!
# Lengths and scalar products of vector-valued fields

For `st:a15-coulomb:approximation`. The pointwise length is a norm on each fibre. The
classical derivative of `χ F` is `χ ∇F + dχ ⊗ F`, and the length of the second term is the
product of the lengths.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function Bundle
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X)
open Sequence.Bundle (dTensor frame formNorm values extend extend_at extend_smooth)

local notation "I" => 𝓘(ℝ, X)

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}
    {g : BilinearField I M} (hg : IsRiemannian I g)

theorem length_add_le (U W : Field M V i) (x : M) :
    length hg (U + W) x ≤ length hg U x + length hg W x := by
  change ‖values (frame hg x) (U x + W x)‖ ≤ _
  rw [map_add]
  exact norm_add_le _ _

theorem length_smul (c : M → ℝ) (U : Field M V i) (x : M) :
    length hg (fun p => c p • U p) x = |c x| * length hg U x := by
  change ‖values (frame hg x) (c x • U x)‖ = _
  rw [map_smul,norm_smul]
  rfl

theorem length_neg (U : Field M V i) (x : M) : length hg (-U) x = length hg U x := by
  change ‖values (frame hg x) (-U x)‖ = _
  rw [map_neg,norm_neg]
  rfl

theorem length_sub_comm (U W : Field M V i) (x : M) :
    length hg (U - W) x = length hg (W - U) x := by
  rw [← length_neg hg (U - W),neg_sub]

theorem length_sub_le (U W : Field M V i) (x : M) :
    length hg (U - W) x ≤ length hg U x + length hg W x := by
  rw [sub_eq_add_neg]
  refine (length_add_le hg U (-W) x).trans_eq ?_
  rw [length_neg]

theorem length_nonneg (U : Field M V i) (x : M) : 0 ≤ length hg U x :=
  Sequence.Bundle.length_nonneg hg U x

theorem length_dTensor (χ : M → ℝ) (U : Field M V i) (x : M) :
    length hg (dTensor χ U) x = length hg (differential χ) x * length hg U x := by
  have h := Sequence.Bundle.length_dTensor_sq hg χ U x
  have he : mvfderiv I χ x (gradient I g χ x) = g x (gradient I g χ x) (gradient I g χ x) :=
    (hg.toSmoothMetric.gradient_pairing χ x _).symm
  rw [he] at h
  have h₀ : 0 ≤ g x (gradient I g χ x) (gradient I g χ x) := by
    by_cases hz : gradient I g χ x = 0
    · rw [hz,map_zero]
    · exact (hg.positive x _ hz).le
  rw [length_gradient]
  refine (sq_eq_sq₀ (length_nonneg hg _ x) (mul_nonneg (Real.sqrt_nonneg _)
    (length_nonneg hg _ x))).mp ?_
  rw [mul_pow,Real.sq_sqrt h₀]
  exact h

variable {U : Field M V i} {χ : M → ℝ}

omit [IsManifold I ∞ M] in
theorem values_differentiable {f : M → V} {x : M}
    (h : ContMDiffAt I ((I).prod 𝓘(ℝ, V)) ∞ (T% (fun q => f q : ∀ q, Bundle.Trivial M V q)) x) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ f x := by
  rw [contMDiffAt_section] at h
  exact h

theorem Smooth.smul (hU : Smooth U) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) :
    Smooth (fun p => χ p • U p) :=
  ⟨fun W hW ho Y hY => hχ.contMDiffOn.smul_section (hU.regular W hW ho Y hY)⟩

/-- The classical product rule, with the new slot first. -/
theorem Smooth.cov_smul (hg : SmoothMetric I g) (hU : Smooth U) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) :
    cov hg (fun p => χ p • U p) = (fun p => χ p • cov hg U p) + dTensor χ U := by
  funext p
  rw [(hU.smul hχ).cov_eq,hU.cov_eq]
  ext v
  let Y : Fin i → TangentField X M := fun j => extend p (v j.succ)
  let f : M → V := Sequence.Bundle.eval U Y
  have hf : ContMDiffAt I 𝓘(ℝ, V) ∞ f p :=
    values_differentiable ((hU.regular _ (subset_univ _) (chartAt X p).open_source Y
      fun j => extend_smooth _).contMDiffAt
        ((chartAt X p).open_source.mem_nhds (mem_chart_source X p)))
  have hd : mvfderiv I (fun q => χ q • f q) p (v 0) =
      χ p • mvfderiv I f p (v 0) + mvfderiv I χ p (v 0) • f p := by
    change mvfderiv I (χ • f) p (v 0) = _
    rw [mvfderiv_smul (hχ.mdifferentiable (by simp) p) (hf.mdifferentiableAt (by simp))]
    rfl
  have he : f p = U p (Fin.tail v) := by
    change U p (fun j => extend p (v j.succ) p) = _
    simp only [extend_at]
    rfl
  change _ = χ p • Sequence.Bundle.derivative hg (flat M V) hU.regular isOpen_univ p v +
    Sequence.Bundle.cotensor (mvfderiv I χ p).toLinearMap (U p) v
  rw [Sequence.Bundle.derivative_formula hg _ _ _ (mem_univ p),
    Sequence.Bundle.derivative_formula hg _ _ _ (mem_univ p),
    Sequence.Bundle.cotensor_apply,Sequence.Bundle.rate,Sequence.Bundle.rate,smul_sub,
    Finset.smul_sum]
  change mvfderiv I (fun q => χ q • f q) p (v 0) - _ = _
  rw [hd,he,add_sub_right_comm]
  rfl

theorem Smooth.sub (hU : Smooth U) {W : Field M V i} (hW : Smooth W) : Smooth (U - W) :=
  ⟨fun O hO ho Y hY => (hU.regular O hO ho Y hY).sub_section (hW.regular O hO ho Y hY)⟩

end Curvature.Coulomb
