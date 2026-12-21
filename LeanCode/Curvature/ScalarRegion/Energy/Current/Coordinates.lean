import Curvature.ScalarRegion.Energy.Current.Basic

/-!
# Scalar contractions in an adapted frame

For `st:fm187-1:cut-energy`, evaluate the trace in any pointwise
adapted basis. The derivative still uses the original chart.
-/

open Filter Module Set
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Bel Chart

namespace CutData

variable (R : CutData)

def covariant (Y : ChartPoint → ChartPoint) (p : ChartPoint) : ChartPoint →L[ℝ] ChartPoint :=
  fderivWithin ℝ Y R.O p +
    (R.g p).inverse.comp ((koszul (fderivWithin ℝ R.g R.O p)).flip (Y p))

theorem covariant_apply (Y : ChartPoint → ChartPoint) (p X : ChartPoint) :
    R.covariant Y p X = Region.D R.O R.g Y p X := rfl

theorem div_trace (Y : ChartPoint → ChartPoint) (p : ChartPoint) :
    R.div Y p = traceL (R.covariant Y p) := by
  rw [traceL_eq_sum _ Region.basis]
  simp only [div,Basis.dualBasis_apply,covariant_apply]

theorem connection_eq {p : ChartPoint} {U : Set ChartPoint} {G : ChartPoint → Form ChartPoint}
    (hp : p ∈ R.O) (hu : p ∈ U) (hg : IsMetricOn G U) (he : EqOn G R.g (R.O ∩ U))
    (X Y : ChartPoint) : Region.connection R.O R.g p X Y = christoffel G p X Y := by
  rw [Region.connection,christoffel_apply,← he ⟨hp,hu⟩,
    ChartSmooth.derivative_eq R.unique hg.isOpen hg.smooth he hp hu]

end CutData

namespace Frame

variable {R : CutData} (F : Frame R) {p : ChartPoint}

theorem coord (hp : p ∈ R.O) (X : ChartPoint) (i : Slot) :
    (F.e p).repr X i = WeylArray.sign i * R.g p X (F.e p i) := by
  have he (j : Slot) : R.g p (F.e p j) (F.e p i) =
      if j = i then WeylArray.sign j else 0 := F.ortho p hp j i
  have ha : R.g p X (F.e p i) = (F.e p).repr X i * WeylArray.sign i := by
    conv_lhs => rw [← (F.e p).sum_repr X]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,he,
      mul_ite,mul_zero,Fintype.sum_ite_eq']
  rw [ha,mul_left_comm,← sq,WeylArray.sign_sq,mul_one]

theorem spatial_ortho (hp : p ∈ R.O) (i : Spatial) :
    R.g p (F.e p i.succ) (R.T p) = 0 := by
  rw [← F.first p hp]
  exact (F.ortho p hp i.succ 0).trans (if_neg i.succ_ne_zero)

theorem spatial_time (hp : p ∈ R.O) (i : Spatial) : (F.e p i.succ).1 = 0 := by
  have h := F.spatial_ortho hp i
  rw [R.symm hp,R.normal p hp] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (R.lapse p hp).ne')

theorem expand (hp : p ∈ R.O) (X : ChartPoint) :
    (-R.g p X (R.T p)) • R.T p +
      (∑ i : Spatial, R.g p X (F.e p i.succ) • F.e p i.succ) = X := by
  have he := (F.e p).sum_repr X
  rw [Fin.sum_univ_succ] at he
  simpa only [F.coord hp,F.first p hp,WeylArray.sign_zero,WeylArray.sign_succ,
    neg_one_mul,one_mul] using he

theorem eval (hp : p ∈ R.O) (A : row) (X : ChartPoint) :
    A X = -R.g p X (R.T p) * A (R.T p) +
      ∑ i : Spatial, R.g p X (F.e p i.succ) * A (F.e p i.succ) := by
  simpa only [map_add,map_sum,map_smul,smul_eq_mul] using congrArg A (F.expand hp X).symm

theorem div_frame (hp : p ∈ R.O) (Y : ChartPoint → ChartPoint) :
    R.div Y p = -R.g p (R.covariant Y p (R.T p)) (R.T p) +
      ∑ i : Spatial, R.g p (R.covariant Y p (F.e p i.succ)) (F.e p i.succ) := by
  rw [R.div_trace,traceL_eq_sum _ (F.e p),Fin.sum_univ_succ]
  simp only [F.coord hp,F.first p hp,WeylArray.sign_zero,WeylArray.sign_succ,
    neg_one_mul,one_mul]

end Frame
end Curvature.ScalarRegion
