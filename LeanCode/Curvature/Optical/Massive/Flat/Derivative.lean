import Curvature.Sharp.Euclidean.Distribution
import Curvature.Sobolev.VectorDistribution.Complex

/-!
# Constant maps and derivatives on the entire planar Sobolev scale

For `st:fd110-1:flat` and `st:fd110-1:graph`, test the multiplier
directly against the reflected Fourier transform of a compact test.
This also handles input orders below zero.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal Real SchwartzMap LineDeriv
noncomputable section

namespace Curvature.Optical.Massive.Flat

open Sharp (X)
open Sharp.Euclidean (single_symbol waveNumber)
open Sobolev Sobolev.VectorDistribution

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def matrix (a : ℝ) (A : W →L[ℂ] V) : Hs a 2 W →L[ℂ] Hs a 2 V :=
  (Hs.store a 2 V).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    A.compLpL 2 volume ∘L (Hs.store a 2 W).toContinuousLinearEquiv.toContinuousLinearMap

theorem matrix_frequency {a : ℝ} (A : W →L[ℂ] V) (u : Hs a 2 W) :
    (matrix a A u).frequency =ᵐ[volume] fun ξ => A (u.frequency ξ) := by
  filter_upwards [A.coeFn_compLpL u.stored] with ξ hξ
  change weight ξ ^ (-a) • (A.compLpL 2 volume u.stored) ξ = A (weight ξ ^ (-a) • u.stored ξ)
  rw [hξ, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]

theorem matrix_bound {a : ℝ} (A : W →L[ℂ] V) (u : Hs a 2 W) :
    ‖matrix a A u‖ ≤ ‖A‖ * ‖u‖ := by
  change ‖A.compLpL 2 volume u.stored‖ ≤ ‖A‖ * ‖u.stored‖
  exact A.norm_compLp_le u.stored

theorem matrix_test [CompleteSpace W] [CompleteSpace V] {a : ℝ} (A : W →L[ℂ] V)
    (u : Hs a 2 W) (φ : Test 2 ℂ) :
    (complexInjection a (matrix a A u)).val φ = A ((complexInjection a u).val φ) := by
  rw [complexInjection_apply, complexInjection_apply,
    Hs.action_of_representative _ (matrix_frequency A u), Hs.action_integral,
    ← A.integral_comp_comm (Hs.integrable_action u _)]
  exact integral_congr_ae (.of_forall fun ξ => (map_smul A _ _).symm)

private theorem partial_exists (a : ℝ) (i : Fin 2) :
    ∃ T : Hs (a+1) 2 W →L[ℂ] Hs a 2 W, ∀ u,
      ‖T u‖ ≤ ‖u‖ ∧
      (T u).frequency =ᵐ[volume] fun ξ => waveNumber i ξ • u.frequency ξ := by
  let α : MultiIndex 2 := Pi.single i 1
  let r := a + 1
  let s := r - ((∑ j, α j : ℕ) : ℝ)
  let T : Hs r 2 W →ₗ[ℂ] Hs s 2 W := {
    toFun := Hs.partialClass α
    map_add' u v := by
      apply Hs.frequency_ext
      refine (Hs.frequency_partialClass α (u+v)).trans
        (EventuallyEq.trans ?_ (Hs.frequency_add (Hs.partialClass α u) (Hs.partialClass α v)).symm)
      filter_upwards [Hs.frequency_add u v, Hs.frequency_partialClass α u,
        Hs.frequency_partialClass α v] with ξ he hu hv
      simp only [Pi.add_apply, hu, hv, Hs.derivativeFrequency, he, smul_add]
    map_smul' c u := by
      apply Hs.frequency_ext
      refine (Hs.frequency_partialClass α (c • u)).trans
        (EventuallyEq.trans ?_ (Hs.frequency_smul c (Hs.partialClass α u)).symm)
      filter_upwards [Hs.frequency_smul c u, Hs.frequency_partialClass α u] with ξ he hu
      simp only [Pi.smul_apply, hu, Hs.derivativeFrequency, he]
      exact smul_comm _ _ _ }
  have hs : s = a := by simp [s,r,α]
  suffices ∃ F : Hs r 2 W →L[ℂ] Hs s 2 W, ∀ u,
      ‖F u‖ ≤ ‖u‖ ∧ (F u).frequency =ᵐ[volume] fun ξ => waveNumber i ξ • u.frequency ξ by
    rwa [hs] at this
  refine ⟨T.mkContinuous 1 (fun u => by rw [one_mul]; exact Hs.norm_partialClass_le α u),
    fun u => ⟨Hs.norm_partialClass_le α u, ?_⟩⟩
  refine (Hs.frequency_partialClass α u).trans (.of_forall fun ξ => ?_)
  rw [Hs.derivativeFrequency, show multiSymbol α ξ = _ from single_symbol i ξ]

def derivative (a : ℝ) (i : Fin 2) : Hs (a+1) 2 W →L[ℂ] Hs a 2 W :=
  (partial_exists a i).choose

theorem derivative_bound (a : ℝ) (i : Fin 2) (u : Hs (a+1) 2 W) :
    ‖derivative a i u‖ ≤ ‖u‖ :=
  ((partial_exists a i).choose_spec u).1

theorem derivative_frequency (a : ℝ) (i : Fin 2) (u : Hs (a+1) 2 W) :
    (derivative a i u).frequency =ᵐ[volume] fun ξ => waveNumber i ξ • u.frequency ξ :=
  ((partial_exists a i).choose_spec u).2

theorem derivative_test [CompleteSpace W] (a : ℝ) (i : Fin 2)
    (u : Hs (a+1) 2 W) (φ : Test 2 ℂ) :
    (complexInjection a (derivative a i u)).val φ =
      -(complexInjection (a+1) u).val (testD [axis i] φ) := by
  have he : schwartz (testD [axis i] φ) = ∂_{axis i} (schwartz φ) := by ext; rfl
  rw [complexInjection_apply, complexInjection_apply, he,
    Hs.action_of_representative _ (derivative_frequency a i u),
    Hs.action_integral, ← integral_neg]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [axis, schwartz_derivative (schwartz φ) i (-ξ)]
  simp only [waveNumber, PiLp.neg_apply, Complex.real_smul, Complex.ofReal_neg, smul_eq_mul,
    ← mul_smul, ← neg_smul]
  congr 1
  ring

end Curvature.Optical.Massive.Flat
