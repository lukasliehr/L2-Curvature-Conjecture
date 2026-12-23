import Curvature.Recovery.ArrayDual.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The dual gradient norm under linear maps of the values

For `st:fd171-2:array-dual`. A linear map `A` of the value space moves to the tests as its adjoint,
which changes the gradient length by at most the factor `‖A‖`. So the dual norm of `A Z` is at most
`‖A‖` times the dual norm of `Z`, with equality for isometries. For the coordinates of a finite
array this bounds each entry by the array and the array by the sum of its entries.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Recovery.ArrayDual

open Chart (Form gram)
open Restart.Completed (Positive leafVolume length pair pair_frame)
open Sobolev (Domain axis)
open Sobolev.Homogeneous (Test)

local notation "X" => Domain 3

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']

omit [CompleteSpace F] [CompleteSpace F'] in
theorem length_comp_le {B : Form X} (hB : Positive B) (A : F →L[ℝ] F') (U : X →L[ℝ] F) :
    length B (A.comp U) ≤ ‖A‖ * length B U := by
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (norm_nonneg A) (length_nonneg B U))).2
  obtain ⟨b,hb⟩ := hB.exists_frame
  rw [mul_pow,hB.length_sq,hB.length_sq,pair_frame hb,pair_frame hb,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

omit [CompleteSpace F] [CompleteSpace F'] in
theorem testNorm_comp_le (M : LeafMetric) (A : F →L[ℝ] F') (Ψ : Test F) :
    testNorm M.G (TestFunction.postcompCLM A Ψ) ≤ ‖A‖ₑ * testNorm M.G Ψ := by
  have h (x : X) : fderiv ℝ (TestFunction.postcompCLM A Ψ) x = A.comp (fderiv ℝ Ψ x) := by
    rw [TestFunction.postcompCLM_apply]
    exact (A.hasFDerivAt.comp x (Ψ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
  have hl (x : X) : ‖length (M.G x) (fderiv ℝ (TestFunction.postcompCLM A Ψ) x)‖ ≤
      ‖A‖ * ‖length (M.G x) (fderiv ℝ Ψ x)‖ := by
    rw [h,Real.norm_of_nonneg (length_nonneg _ _),Real.norm_of_nonneg (length_nonneg _ _)]
    exact length_comp_le (M.positive x) A _
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall hl) 2).trans_eq ?_
  rw [ofReal_norm]
  rfl

/-- The dual norm under a linear map of the values. -/
theorem dualNorm_map_le (M : LeafMetric) (A : F →L[ℝ] F') (Z : X → F) :
    dualNorm M.G (fun x => A (Z x)) ≤ ‖A‖ₑ * dualNorm M.G Z := by
  refine (dualNorm_le_iff M).mpr fun Ψ => ?_
  have h : action M.G (fun x => A (Z x)) Ψ =
      action M.G Z (TestFunction.postcompCLM (ContinuousLinearMap.adjoint A) Ψ) := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ⟪A (Z x),Ψ x⟫ = ⟪Z x,TestFunction.postcompCLM (ContinuousLinearMap.adjoint A) Ψ x⟫
    rw [TestFunction.postcompCLM_apply]
    exact (ContinuousLinearMap.adjoint_inner_right A (Z x) (Ψ x)).symm
  have hn : ‖ContinuousLinearMap.adjoint A‖ₑ = ‖A‖ₑ := by
    rw [← ofReal_norm,← ofReal_norm,LinearIsometryEquiv.norm_map]
  calc ENNReal.ofReal |action M.G (fun x => A (Z x)) Ψ| ≤ dualNorm M.G Z *
        testNorm M.G (TestFunction.postcompCLM (ContinuousLinearMap.adjoint A) Ψ) :=
        h ▸ action_le M _
    _ ≤ dualNorm M.G Z * (‖A‖ₑ * testNorm M.G Ψ) := by
        gcongr
        exact (testNorm_comp_le M _ Ψ).trans_eq (by rw [hn])
    _ = ‖A‖ₑ * dualNorm M.G Z * testNorm M.G Ψ := by ring

private theorem isometry_le (M : LeafMetric) (A : F ≃ₗᵢ[ℝ] F') (Z : X → F) :
    dualNorm M.G (fun x => A (Z x)) ≤ dualNorm M.G Z := by
  refine (dualNorm_map_le M (A.toContinuousLinearEquiv : F →L[ℝ] F') Z).trans
    ((mul_le_mul_left ?_ _).trans_eq (one_mul _))
  rw [← ofReal_norm,ENNReal.ofReal_le_one]
  exact A.toLinearIsometry.norm_toContinuousLinearMap_le

/-- Isometric value spaces give the same dual norm, also at the value infinity. -/
theorem dualNorm_isometry (M : LeafMetric) (A : F ≃ₗᵢ[ℝ] F') (Z : X → F) :
    dualNorm M.G (fun x => A (Z x)) = dualNorm M.G Z := by
  refine le_antisymm (isometry_le M A Z) ?_
  simpa only [LinearIsometryEquiv.symm_apply_apply] using isometry_le M A.symm fun x => A (Z x)

section Entries

variable {κ : Type*} [Fintype κ] (M : LeafMetric) (Z : X → EuclideanSpace ℝ κ)

/-- Each entry is bounded by the array. -/
theorem dualNorm_entry_le (a : κ) : dualNorm M.G (fun x => Z x a) ≤ dualNorm M.G Z := by
  refine (dualNorm_map_le M (EuclideanSpace.proj (𝕜 := ℝ) a) Z).trans
    ((mul_le_mul_left ?_ _).trans_eq (one_mul _))
  rw [← ofReal_norm,ENNReal.ofReal_le_one]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le v a

/-- The inclusion of one label. -/
private def slot [DecidableEq κ] (a : κ) : ℝ →L[ℝ] EuclideanSpace ℝ κ :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single a (1:ℝ))

private theorem slot_norm [DecidableEq κ] (a : κ) : ‖slot a‖ₑ = 1 := by
  rw [← ofReal_norm,slot,ContinuousLinearMap.norm_toSpanSingleton,PiLp.norm_single,
    norm_one,ENNReal.ofReal_one]

private theorem slot_sum [DecidableEq κ] (v : EuclideanSpace ℝ κ) : v = ∑ a, slot a (v a) := by
  ext b
  simp [slot,Pi.single_apply]

/-- The array is bounded by the sum of its entries. -/
theorem dualNorm_le_sum (hZ : Continuous Z) :
    dualNorm M.G Z ≤ ∑ a, dualNorm M.G (fun x => Z x a) := by
  classical
  have hc (a : κ) : Continuous fun x => slot a (Z x a) :=
    (slot a).continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp hZ)
  calc dualNorm M.G Z = dualNorm M.G (fun x => ∑ a, slot a (Z x a)) :=
        congrArg _ (funext fun x => slot_sum (Z x))
    _ ≤ ∑ a, dualNorm M.G (fun x => slot a (Z x a)) := dualNorm_sum_le M _ hc
    _ ≤ _ := Finset.sum_le_sum fun a _ =>
        (dualNorm_map_le M (slot a) fun x => Z x a).trans_eq (by rw [slot_norm,one_mul])

/-- An array with one label has the dual norm of its entry. -/
theorem dualNorm_unique [Unique κ] : dualNorm M.G Z = dualNorm M.G (fun x => Z x default) := by
  classical
  refine le_antisymm ?_ (dualNorm_entry_le M Z default)
  have h : Z = fun x => slot default (Z x default) := funext fun x =>
    (slot_sum (Z x)).trans (Fintype.sum_unique fun a => slot a (Z x a))
  have hs := dualNorm_map_le M (slot (default : κ)) fun x => Z x default
  rw [slot_norm,one_mul,← h] at hs
  exact hs

end Entries

end Curvature.Recovery.ArrayDual
