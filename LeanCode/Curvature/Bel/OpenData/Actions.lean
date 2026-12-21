import Curvature.Bel.OpenData
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Defining functions and actions on the closed faces

Definitions 19.40–41 (`st:fd021-1:restrictions`, `st:fd021-1:open-data`).
These formulas apply to every open realization, also to faces of cuts
of zero thickness. The optical level carries the phase normalization
of the original chart.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Region
variable (R : Region) {p : ChartPoint}

theorem graph_hasFDerivAt (hp : p.2 ∈ R.projection) :
    HasFDerivAt (fun q : ChartPoint => q.1 - R.height q.2)
      (ContinuousLinearMap.fst ℝ ℝ ChartSpace -
        (fderiv ℝ R.height p.2).comp (ContinuousLinearMap.snd ℝ ℝ ChartSpace)) p := by
  have hh := (R.height_smooth.contDiffAt
    ((R.toShape.projection_open R.openW).mem_nhds hp)).differentiableAt (by simp)
  exact hasFDerivAt_fst.sub (hh.hasFDerivAt.comp p (f := Prod.snd) hasFDerivAt_snd)

theorem side_smooth {p : ChartPoint} (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ R.sideFunction p :=
  (contDiffAt_const.sub (contDiffAt_snd.norm ℝ hp)).sub (contDiffAt_const.mul contDiffAt_fst)

theorem current_time (hp : p ∈ R.O) (P : ChartPoint → ChartPoint →L[ℝ] ℝ) :
    (R.current P p).1 = P p (R.T p) / R.n p := by
  have h := R.current_pair hp P (R.T p)
  rw [R.symm hp,R.normal p hp,neg_mul,neg_inj] at h
  exact (eq_div_iff (R.lapse p hp).1.ne').mpr ((mul_comm _ _).trans h)

end Region

namespace OpenData

variable {R : Region} {P : ChartPoint → ChartPoint →L[ℝ] ℝ}
    {c : Restrictions R} (A : OpenData c P) {p : ChartPoint}

theorem derivative_graph (hp : p ∈ A.data.face c.graph) (X : ChartPoint) :
    fderiv ℝ (A.data.f c.graph) p X = X.1 - fderiv ℝ R.height p.2 X.2 := by
  have hd := R.graph_hasFDerivAt (p := p) ⟨p,A.face_O hp,rfl⟩
  rw [A.face_derivative hp]
  exact DFunLike.congr_fun (hd.hasFDerivWithinAt.fderivWithin (R.unique p (A.face_O hp))) X

theorem derivative_top (hp : p ∈ A.data.face c.top) (X : ChartPoint) :
    fderiv ℝ (A.data.f c.top) p X = -X.1 := by
  have h : HasFDerivAt (fun q : ChartPoint => c.ell - q.1)
      (-ContinuousLinearMap.fst ℝ ℝ ChartSpace) p := hasFDerivAt_fst.const_sub c.ell
  rw [A.face_derivative hp]
  exact DFunLike.congr_fun (h.hasFDerivWithinAt.fderivWithin (R.unique p (A.face_O hp))) X

theorem derivative_bottom (s : c.Low) (hp : p ∈ A.data.face (c.bottom s)) (X : ChartPoint) :
    fderiv ℝ (A.data.f (c.bottom s)) p X = X.1 := by
  have h : HasFDerivAt (fun q : ChartPoint => q.1 - s.val)
      (ContinuousLinearMap.fst ℝ ℝ ChartSpace) p := hasFDerivAt_fst.sub_const s.val
  rw [A.face_derivative hp]
  exact DFunLike.congr_fun (h.hasFDerivWithinAt.fderivWithin (R.unique p (A.face_O hp))) X

theorem derivative_side (hp : p ∈ A.data.face c.side) :
    fderiv ℝ (A.data.f c.side) p = fderiv ℝ R.sideFunction p := by
  have h : p ∈ R.side := ((A.face_side ▸ hp : p ∈ c.D ∩ R.side)).2
  rw [A.face_derivative hp]
  exact fderivWithin_eq_fderiv (R.unique p (A.face_O hp))
    ((R.side_smooth (R.side_nonzero p h)).differentiableAt (by simp))

theorem derivative_light (o : c.Opt) (hp : p ∈ A.data.face (c.light o)) :
    fderiv ℝ (A.data.f (c.light o)) p = fderivWithin ℝ o.val.1.u R.O p := by
  have hu := o.val.1.smoothu.smoothOn.differentiableOn (by simp) p (A.face_O hp)
  rw [A.face_derivative hp]
  exact (hu.hasFDerivWithinAt.sub_const o.val.2).fderivWithin (R.unique p (A.face_O hp))

theorem action_graph (hp : p ∈ A.data.face c.graph) :
    A.data.action c.graph A.V p = R.density p *
      ((R.current P p).1 - fderiv ℝ R.height p.2 (R.current P p).2) := by
  rw [Cuts.Data.action, A.weighted p (A.face_subset hp),map_smul,smul_eq_mul,A.derivative_graph hp]

theorem action_top (hp : p ∈ A.data.face c.top) :
    A.data.action c.top A.V p = -(R.density p * (P p (R.T p) / R.n p)) := by
  rw [Cuts.Data.action,A.weighted p (A.face_subset hp),map_smul,smul_eq_mul,
    A.derivative_top hp,R.current_time (A.face_O hp),mul_neg]

theorem action_bottom (s : c.Low) (hp : p ∈ A.data.face (c.bottom s)) :
    A.data.action (c.bottom s) A.V p = R.density p * (P p (R.T p) / R.n p) := by
  rw [Cuts.Data.action,A.weighted p (A.face_subset hp),map_smul,smul_eq_mul,
    A.derivative_bottom s hp,R.current_time (A.face_O hp)]

theorem action_light (o : c.Opt) (hp : p ∈ A.data.face (c.light o)) :
    A.data.action (c.light o) A.V p =
      -(R.density p * (o.val.1.b p)⁻¹ * P p (o.val.1.L p)) := by
  have h := A.face_O hp
  rw [Cuts.Data.action,A.weighted p (A.face_subset hp),map_smul,smul_eq_mul,
    A.derivative_light o hp,o.val.1.differential p h,R.symm h,R.current_pair h]
  ring

theorem action_side (hp : p ∈ A.data.face c.side) :
    A.data.action c.side A.V p = -(R.density p * P p (Region.sideGradient R.toShape R.g p)) := by
  have h := A.face_O hp
  have hd : fderiv ℝ R.sideFunction p = R.g p (Region.sideGradient R.toShape R.g p) :=
    ((R.invertible h).self_apply_inverse _).symm
  rw [Cuts.Data.action,A.weighted p (A.face_subset hp),map_smul,smul_eq_mul,
    A.derivative_side hp,hd,R.symm h,R.current_pair h,mul_neg]

end OpenData
end Curvature.Bel
