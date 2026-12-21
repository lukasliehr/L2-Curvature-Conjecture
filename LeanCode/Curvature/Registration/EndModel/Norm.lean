import Curvature.Einstein.EndWaves.Wave
import Curvature.Registration.SmallGraph.LineEstimates
import Curvature.Analysis.MatrixEstimates

/-!
# Operator and entry norms for the comparison metric

For `st:fd217-1:registration`, use the Euclidean metric on both
coordinate spaces. The inverse bound is on the map from covectors
to vectors. The derivative estimate keeps every ordered entry.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Topology Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.EndModel

open Einstein (Sym Mat metric jet jetNorm)
local notation "Target" => Einstein.X
open Sobolev (axis)

theorem form_dot (A : Mat 4) (v w : Target) :
    RicciCoordinates.form A v w = v.ofLp ⬝ᵥ A *ᵥ w.ofLp := by
  rw [RicciCoordinates.form_apply,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

def asForm : Sym 4 →L[ℝ] Chart.Form Target :=
  LinearMap.toContinuousLinearMap {
    toFun A := RicciCoordinates.form A.val
    map_add' := by
      intro A B
      ext v w
      rw [Submodule.coe_add,form_dot,add_mulVec,dotProduct_add]
      exact congrArg₂ (· + ·) (form_dot _ _ _).symm (form_dot _ _ _).symm
    map_smul' := by
      intro c A
      ext v w
      rw [Submodule.coe_smul_of_tower,form_dot,smul_mulVec,dotProduct_smul]
      exact congrArg (c • ·) (form_dot _ _ _).symm }

theorem form_bound (A : Sym 4) : ‖asForm A‖ ≤ ‖A.val‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  change ‖RicciCoordinates.form A.val v w‖ ≤ _
  rw [form_dot]
  have he : v.ofLp ⬝ᵥ A.val *ᵥ w.ofLp = ⟪euclideanOperator A.val w,v⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  rw [he]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (A.val.l2_opNorm_mulVec w) (norm_nonneg _)

theorem inverse_bound {A : Sym 4} (ha : A ∈ Einstein.regular) :
    ‖(asForm A).inverse‖ ≤ ‖A.val⁻¹‖ := by
  have hi : (asForm A).IsInvertible := RicciCoordinates.form_invertible (Einstein.det_ne_zero ha)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro α
  let v := (asForm A).inverse α
  let u := euclideanOperator A.val v
  have hα : asForm A v = α := hi.self_apply_inverse α
  have he : ‖u‖^2 = α u := by
    calc
      _ = u.ofLp ⬝ᵥ A.val *ᵥ v.ofLp := by
        rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
        rfl
      _ = asForm A v u := (form_dot _ _ _).symm.trans (RicciCoordinates.form_symm (Einstein.symm A) u v)
      _ = α u := DFunLike.congr_fun hα _
  have hu : ‖u‖ ≤ ‖α‖ := by
    rcases (norm_nonneg u).eq_or_lt with h|h
    · rw [← h]; exact norm_nonneg _
    apply le_of_mul_le_mul_right _ h
    rw [← sq,he]
    exact (Real.le_norm_self _).trans (α.le_opNorm _)
  have he' : euclideanOperator A.val⁻¹ u = v := by
    unfold u
    rw [← euclideanOperator_mul,A.val.nonsing_inv_mul (A.val.isUnit_iff_isUnit_det.mp ha),
      euclideanOperator_one]
  change ‖v‖ ≤ _
  exact (congrArg norm he').symm.trans_le (((A.val⁻¹).l2_opNorm_mulVec u).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))

theorem derivative_form {g : Target → Sym 4} {x : Target}
    (hg : DifferentiableAt ℝ g x) (v : Target) :
    fderiv ℝ (metric g) x v = asForm (fderiv ℝ g x v) :=
  DFunLike.congr_fun (asForm.hasFDerivAt.comp x hg.hasFDerivAt).fderiv v

theorem entry_length {g : Target → Sym 4} {x : Target} (hg : DifferentiableAt ℝ g x) :
    SmallGraph.entryLength (fderiv ℝ (metric g) x) = jetNorm (jet g x) := by
  rw [SmallGraph.entryLength,Einstein.jetNorm_eq]
  simp only [derivative_form hg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (· ^ 2) (RicciCoordinates.form_axis (jet g x i).val j k)

end Curvature.Registration.EndModel
