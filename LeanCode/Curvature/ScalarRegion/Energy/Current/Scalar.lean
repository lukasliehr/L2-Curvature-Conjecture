import Curvature.ScalarRegion.Energy.Current.Cancellation
import Curvature.ScalarRegion.Energy.Current.Divergence
import Curvature.ScalarRegion.Energy.Current.Normal

/-!
# Scalar current and divergence in the comparison chart

For `st:fm187-1:cut-energy` use the decomposition obtained by raising the
current one-form. Only the two first derivatives of its scalar coefficients
require a Hessian. Their mixed Hessian terms cancel at the given point.
-/

open Filter Module Set
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion.Frame
open Bel

variable {R : CutData} (F : Frame R) {p : ChartPoint} {f : ChartPoint → ℝ}

def scalarCurrent (f : ChartPoint → ℝ) (p : ChartPoint) :=
  R.halfSquare f p • R.T p - R.timeDerivative f p • F.gradient f p

theorem scalarCurrent_germ (hp : p ∈ R.O) (hf : Germ R.O p f) :
    Germ R.O p (F.scalarCurrent f) :=
  Germ.sub (Germ.smul (CutData.half_germ hp hf) (R.smoothT p hp))
    (Germ.smul (CutData.time_germ hp hf) (F.gradient_germ hp hf))

theorem scalarCurrent_eq (hp : p ∈ R.O) (f : ChartPoint → ℝ) :
    -(R.g p).inverse (stress (R.g p) (fderivWithin ℝ f R.O p) (R.T p)) =
      F.scalarCurrent f p := by
  rw [stress,map_sub,map_smul,map_smul,(R.invertible hp).inverse_apply_self,neg_sub]
  rfl

theorem div_scalarCurrent (hp : p ∈ R.O) (hf : Germ R.O p f) :
    R.div (F.scalarCurrent f) p =
      -(F.source f p * fderivWithin ℝ f R.O p (R.T p)) -
        fderivWithin ℝ f R.O p (R.covariant R.T p (F.gradient f p)) := by
  obtain ⟨B⟩ := representative hp hf
  have ha := CutData.half_germ hp hf
  have ht := CutData.time_germ hp hf
  have hg := F.gradient_germ hp hf
  have hT := R.smoothT p hp
  unfold scalarCurrent
  rw [R.div_sub hp (Germ.smul ha hT) (Germ.smul ht hg),
    R.div_smul hp ha hT,R.div_smul hp ht hg,F.div_normal hp,mul_zero,zero_add,source]
  have hc := B.cancellation F
  rw [CutData.timeDerivative]
  linarith only [hc]

variable {K : Type*} [Fintype K] (Z : Field R K)

theorem current_energy (hp : p ∈ R.O) :
    R.current (Z.P .energy) p = ∑ m, F.scalarCurrent (Z.z m) p := by
  change -(R.g p).inverse (Z.Q p (R.T p)) = _
  rw [Field.Q,map_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => F.scalarCurrent_eq hp (Z.z m)

theorem div_components (hp : p ∈ R.Ω) :
    R.div (R.current (Z.P .energy)) p =
      ∑ m, (-(F.source (Z.z m) p * Z.d m p (R.T p)) +
        (∑ j : Spatial, (∑ i : Spatial, F.k p i j * Z.d m p (F.e p i.succ)) *
          Z.d m p (F.e p j.succ)) +
        ∑ i : Spatial, F.a p i * (Z.d m p (F.e p i.succ) * Z.d m p (R.T p))) := by
  have he : EqOn (R.current (Z.P .energy)) (fun q => ∑ m, F.scalarCurrent (Z.z m) q) R.O :=
    fun q hq => F.current_energy Z hq
  rw [R.div_congr hp.1 he,R.div_sum hp.1 (X := fun m => F.scalarCurrent (Z.z m))
    (fun m => F.scalarCurrent_germ hp.1 (Z.smooth m p (Or.inl hp)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [F.div_scalarCurrent hp.1 (Z.smooth m p (Or.inl hp)),sub_eq_add_neg,gradient,
    F.normal_work hp.1,add_assoc]
  rfl

end Curvature.ScalarRegion.Frame
