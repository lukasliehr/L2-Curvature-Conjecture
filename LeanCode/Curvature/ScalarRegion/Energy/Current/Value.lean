import Curvature.ScalarRegion.Energy.Current.Normal
import Curvature.ScalarRegion.Energy.Current.Divergence

/-!
# Scalar value current

For `st:fm187-1:cut-energy` maximality removes the divergence of the
clock normal. All scalar components use the same vector field.
-/

open Filter Module Set
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel

variable {R : CutData} {K : Type*} [Fintype K] (Z : Field R K) {p : ChartPoint}

namespace Field

theorem top_value (hp : p ∈ R.O) : Z.P .value p (R.T p) = Z.valueSq p := by
  change -Z.valueSq p * R.g p (R.T p) (R.T p) = _
  rw [R.unit p hp,mul_neg_one,neg_neg]

theorem current_value (hp : p ∈ R.O) :
    R.current (Z.P .value) p = Z.valueSq p • R.T p := by
  change -(R.g p).inverse (-Z.valueSq p • R.g p (R.T p)) = _
  rw [map_smul,(R.invertible hp).inverse_apply_self,neg_smul,neg_neg]

theorem value_germ (hp : p ∈ R.Ω) : Germ R.O p Z.valueSq := by
  unfold valueSq
  simp only [sq]
  exact Germ.sum fun i => Germ.smul (Z.smooth i p (Or.inl hp)) (Z.smooth i p (Or.inl hp))

theorem value_derivative (hp : p ∈ R.Ω) (X : ChartPoint) :
    fderivWithin ℝ Z.valueSq R.O p X = 2 * ∑ m, Z.z m p * Z.d m p X := by
  have hd (m) := Germ.diff (Z.smooth m p (Or.inl hp)) hp.1
  unfold valueSq
  simp only [sq]
  rw [fderivWithin_fun_sum (R.unique p hp.1) (A := fun m q => Z.z m q * Z.z m q)
    (fun m _ => (hd m).mul (hd m)),sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [fderivWithin_fun_mul (R.unique p hp.1) (hd m) (hd m),add_apply,smul_apply,smul_eq_mul,d]
  ring

end Field

namespace Frame

variable (F : Frame R)

include F in
theorem div_value (hp : p ∈ R.Ω) :
    R.div (R.current (Z.P .value)) p = 2 * ∑ m, Z.z m p * Z.d m p (R.T p) := by
  have he : EqOn (R.current (Z.P .value)) (fun q => Z.valueSq q • R.T q) R.O :=
    fun _ hq => Z.current_value hq
  rw [R.div_congr hp.1 he,R.div_smul hp.1 (Z.value_germ hp) (R.smoothT p hp.1),
    F.div_normal hp.1,mul_zero,zero_add,Z.value_derivative hp]

end Frame
end Curvature.ScalarRegion
