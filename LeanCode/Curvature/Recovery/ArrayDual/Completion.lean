import Curvature.Recovery.ArrayDual.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Extension of the pairing to the gradient completion

For `st:fd171-2:array-dual`. The compact smooth tests carry the inner product
`∫ g(DΨ,DΦ) dμ` of the leaf, which is definite since a test of size zero vanishes. When the dual
norm of an array is finite, the pairing with the array extends uniquely to a continuous functional
on the completion, and the norm of the extension is the dual norm. The same holds for every normed
space that contains the tests densely with the gradient norm. Conversely, a continuous extension
exists only for a finite dual norm.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Recovery.ArrayDual

open Chart (Form gram)
open Restart.Completed (Positive leafVolume length pair)
open Sobolev (Domain axis)
open Sobolev.Homogeneous (Test)

local notation "X" => Domain 3

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (M : LeafMetric) {Z : X → F}

/-! ### Any normed space with a dense copy of the tests -/

section Extension

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {e : Test F →ₗ[ℝ] H}

/-- The pairing with a continuous array as a linear map on the tests. -/
def actionLinear (hZ : Continuous Z) : Test F →ₗ[ℝ] ℝ where
  toFun Ψ := action M.G Z Ψ
  map_add' Ψ Φ := action_add M Ψ Φ hZ
  map_smul' c Ψ := action_smul M.G Z c Ψ

/-- The norm of a continuous extension is the dual norm. -/
theorem extension_norm (hd : DenseRange e) (he : ∀ Ψ, ‖e Ψ‖ₑ = testNorm M.G Ψ) {L : H →L[ℝ] ℝ}
    (hL : ∀ Ψ, L (e Ψ) = action M.G Z Ψ) : ‖L‖ₑ = dualNorm M.G Z := by
  refine le_antisymm ?_ ((dualNorm_le_iff M).mpr fun Ψ => ?_)
  · by_cases hf : dualNorm M.G Z = ⊤
    · rw [hf]
      exact le_top
    have h : ‖L‖ ≤ (dualNorm M.G Z).toReal := by
      refine L.opNorm_le_bound ENNReal.toReal_nonneg fun x => ?_
      refine hd.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun Ψ => ?_
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hf (testNorm_lt_top M Ψ).ne) (action_le M Ψ)
      rwa [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,← he,toReal_enorm,← hL,
        ← Real.norm_eq_abs] at h
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal hf)
  · rw [← hL,← he,← Real.enorm_eq_ofReal_abs]
    exact L.le_opENorm _

/-- At a finite dual norm the pairing extends uniquely, with this operator norm. -/
theorem exists_extension (hZ : Continuous Z) (hf : dualNorm M.G Z < ⊤) (hd : DenseRange e)
    (he : ∀ Ψ, ‖e Ψ‖ₑ = testNorm M.G Ψ) : ∃ L : H →L[ℝ] ℝ,
      (∀ Ψ, L (e Ψ) = action M.G Z Ψ) ∧ ‖L‖ₑ = dualNorm M.G Z ∧
        ∀ L' : H →L[ℝ] ℝ, (∀ Ψ, L' (e Ψ) = action M.G Z Ψ) → L' = L := by
  have hb (Ψ : Test F) : ‖actionLinear M hZ Ψ‖ ≤ (dualNorm M.G Z).toReal * ‖e Ψ‖ := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.ne (testNorm_lt_top M Ψ).ne)
      (action_le M Ψ)
    rwa [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_mul,← he,toReal_enorm] at h
  have hL (Ψ : Test F) : (actionLinear M hZ).extendOfNorm e (e Ψ) = action M.G Z Ψ :=
    LinearMap.extendOfNorm_eq hd ⟨_,hb⟩ Ψ
  refine ⟨_,hL,extension_norm M hd he hL,fun L' h => ?_⟩
  refine ContinuousLinearMap.ext fun x => ?_
  exact congrFun (hd.equalizer L'.continuous ((actionLinear M hZ).extendOfNorm e).continuous
    (funext fun Ψ => (h Ψ).trans (hL Ψ).symm)) x

/-- The dual norm is finite exactly when the pairing has a continuous extension. -/
theorem dualNorm_lt_top_iff (hZ : Continuous Z) (hd : DenseRange e)
    (he : ∀ Ψ, ‖e Ψ‖ₑ = testNorm M.G Ψ) :
    dualNorm M.G Z < ⊤ ↔ ∃ L : H →L[ℝ] ℝ, ∀ Ψ, L (e Ψ) = action M.G Z Ψ := by
  refine ⟨fun hf => ?_,fun ⟨L,hL⟩ => ?_⟩
  · obtain ⟨L,hL,-⟩ := exists_extension M hZ hf hd he
    exact ⟨L,hL⟩
  · rw [← extension_norm M hd he hL]
    exact enorm_lt_top

end Extension

/-! ### The completion in the gradient norm -/

theorem pair_add (B : Form X) (U V W : X →L[ℝ] F) : pair B (U + V) W = pair B U W + pair B V W := by
  simp only [pair,add_apply,inner_add_left,mul_add,Finset.sum_add_distrib]

theorem pair_smul (B : Form X) (c : ℝ) (U W : X →L[ℝ] F) :
    pair B (c • U) W = c * pair B U W := by
  simp only [pair,smul_apply,real_inner_smul_left,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The gradient inner product `∫ g(DΨ,DΦ) dμ` of two tests. -/
def gradientPair (Ψ Φ : Test F) : ℝ :=
  ∫ x, pair (M.G x) (fderiv ℝ Ψ x) (fderiv ℝ Φ x) ∂leafVolume M.G

theorem gradientPair_symm (Ψ Φ : Test F) : gradientPair M Ψ Φ = gradientPair M Φ Ψ :=
  integral_congr_ae (.of_forall fun x => (M.positive x).pair_symm _ _)

theorem gradientPair_add (Ψ Φ Θ : Test F) :
    gradientPair M (Ψ + Φ) Θ = gradientPair M Ψ Θ + gradientPair M Φ Θ := by
  rw [gradientPair,gradientPair,gradientPair,
    ← integral_add (form_integrable M Ψ Θ) (form_integrable M Φ Θ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change pair (M.G x) (fderiv ℝ (Ψ + Φ : Test F) x) _ = _
  rw [fderiv_test_add,pair_add]

theorem gradientPair_smul (c : ℝ) (Ψ Φ : Test F) :
    gradientPair M (c • Ψ) Φ = c * gradientPair M Ψ Φ := by
  rw [gradientPair,gradientPair,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change pair (M.G x) (fderiv ℝ (c • Ψ : Test F) x) _ = _
  rw [fderiv_test_smul,pair_smul]

/-- The compact smooth tests with the gradient norm of a leaf. -/
def Tests (_ : LeafMetric) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] := Test F

/-- The underlying test. -/
def Tests.test {M : LeafMetric} (Ψ : Tests M F) : Test F := Ψ

instance : AddCommGroup (Tests M F) := inferInstanceAs (AddCommGroup (Test F))

instance : Module ℝ (Tests M F) := inferInstanceAs (Module ℝ (Test F))

/-- The tests with the gradient inner product. -/
@[reducible] def gradientCore : InnerProductSpace.Core ℝ (Tests M F) where
  inner Ψ Φ := gradientPair M Ψ.test Φ.test
  conj_inner_symm Ψ Φ := (conj_trivial _).trans (gradientPair_symm M Φ.test Ψ.test)
  re_inner_nonneg Ψ := testEnergy_nonneg M Ψ.test
  add_left Ψ Φ Θ := gradientPair_add M Ψ.test Φ.test Θ.test
  smul_left Ψ Φ c := (gradientPair_smul M c Ψ.test Φ.test).trans (by rw [conj_trivial])
  definite Ψ h := eq_zero_of_testNorm M (Ψ := Ψ.test) <| by
    rw [testNorm_eq,show testEnergy M.G Ψ.test = 0 from h,Real.sqrt_zero,ENNReal.ofReal_zero]

instance : NormedAddCommGroup (Tests M F) := (gradientCore M).toNormedAddCommGroup

instance : InnerProductSpace ℝ (Tests M F) := InnerProductSpace.ofCore _

theorem norm_tests (Ψ : Tests M F) : ‖Ψ‖ = √(testEnergy M.G Ψ.test) := rfl

variable (F) in
/-- The gradient completion of the compact smooth tests on a leaf, a Hilbert space. -/
abbrev GradientCompletion := UniformSpace.Completion (Tests M F)

variable (F) in
/-- The tests in their gradient completion. -/
def toCompletion : Test F →ₗ[ℝ] GradientCompletion F M :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := Tests M F)).toLinearMap

theorem enorm_toCompletion (Ψ : Test F) : ‖toCompletion F M Ψ‖ₑ = testNorm M.G Ψ := by
  rw [testNorm_eq,← ofReal_norm]
  exact congrArg ENNReal.ofReal
    ((UniformSpace.Completion.norm_coe (E := Tests M F) Ψ).trans (norm_tests M Ψ))

theorem dense_toCompletion : DenseRange (toCompletion F M) :=
  UniformSpace.Completion.denseRange_coe (α := Tests M F)

/-- At a finite dual norm the pairing with an array extends uniquely to the gradient completion,
and the operator norm of the extension is the dual norm. -/
theorem completion_extension (hZ : Continuous Z) (hf : dualNorm M.G Z < ⊤) :
    ∃ L : GradientCompletion F M →L[ℝ] ℝ,
      (∀ Ψ, L (toCompletion F M Ψ) = action M.G Z Ψ) ∧ ‖L‖ₑ = dualNorm M.G Z ∧
        ∀ L' : GradientCompletion F M →L[ℝ] ℝ,
          (∀ Ψ, L' (toCompletion F M Ψ) = action M.G Z Ψ) → L' = L :=
  exists_extension M hZ hf (dense_toCompletion M) (enorm_toCompletion M)

end Curvature.Recovery.ArrayDual
