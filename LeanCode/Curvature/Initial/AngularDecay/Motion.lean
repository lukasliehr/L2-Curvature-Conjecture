import Curvature.Initial.AngularDecay.Chart

/-!
# Rotation and velocity of the entire graph

The label differential tends to an invertible linear map. The
angular velocity is the sum of an unbounded linear motion and a
rapidly decreasing correction.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Parabolic.Graph (pointMap point horizontal_point vertical_point point_split)

namespace ArcChart

variable (B : ArcChart F w d)

def opL : Mat 3 →L[ℝ] Ambient →L[ℝ] Ambient :=
  ((LinearMap.toContinuousLinearMap.trans
    (LinearEquiv.refl ℝ (Ambient →L[ℝ] Ambient))).comp
      Matrix.toEuclideanLin.toLinearMap).toContinuousLinearMap

def flat : Label →L[ℝ] Ambient :=
  pointMap.comp ((ContinuousLinearMap.snd ℝ ℝ Plane).prod (ContinuousLinearMap.fst ℝ ℝ Plane))

theorem flat_invertible : flat.IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := Parabolic.Graph.vertical.prod Parabolic.Graph.horizontal) ?_ ?_
  · exact ContinuousLinearMap.ext point_split
  exact ContinuousLinearMap.ext fun z => Prod.ext (vertical_point z.2 z.1)
    (horizontal_point z.2 z.1)

def M (t : ℝ) := (euclideanOperator (B.Q t)).comp flat

theorem M_smooth : ContDiffOn ℝ ∞ B.M B.J :=
  (opL.contDiff.comp_contDiffOn B.rotation).clm_comp contDiffOn_const

theorem M_iso : (B.M 0).IsInvertible :=
  (show (euclideanOperator (B.Q 0)).IsInvertible from
    ⟨(Local.iso (B.orthogonal 0 B.zero)).toContinuousLinearEquiv,rfl⟩).comp flat_invertible

def error (p : Space) := B.P p • (d.arc p.1).val

theorem error_fast : Fast B.error (fun _ => 0) := by
  have he := B.fast.smul (Fast.curve (a := fun t => (d.arc t).val) d.arc_smooth.contDiffAt)
  simp only [zero_smul] at he
  exact he

theorem error_smooth : ContDiffOn ℝ ∞ B.error B.U :=
  (B.smooth.sub contDiffOn_snd.fst).smul (d.arc_smooth.comp_contDiffOn contDiffOn_fst)

theorem split {p : Space} (hp : p ∈ B.U) : B.X p = B.M p.1 p.2 + B.error p := by
  have h₁ := EntireGraph.graph_eq (B.Q p.1) (fun _ => B.f p) p.2.2
  have h₂ := EntireGraph.graph_eq (B.Q p.1) (fun _ => p.2.1) p.2.2
  change EntireGraph.F (B.Q p.1) (fun _ => B.f p) p.2.2 =
    EntireGraph.F (B.Q p.1) (fun _ => p.2.1) p.2.2 + _
  rw [h₁,h₂,B.last _ hp.1,error,P,sub_smul]
  abel

theorem smooth_X : ContDiffOn ℝ ∞ B.X B.U :=
  (((B.M_smooth.comp contDiffOn_fst (fun _ hp => hp.1)).clm_apply contDiffOn_snd).add
    B.error_smooth).congr fun _ hp => B.split hp

theorem diff_X {p : Space} (hp : p ∈ B.U) (v : Space) :
    diff v B.X p = (B.M p.1 v.2 + fderiv ℝ B.M p.1 v.1 p.2) + diff v B.error p := by
  have he : B.X =ᶠ[𝓝 p] fun z => B.M z.1 z.2 + B.error z :=
    (B.open_set.eventually_mem hp).mono fun _ hz => B.split hz
  have hm := (B.M_smooth.contDiffAt (B.op.mem_nhds hp.1)).differentiableAt (by simp)
  have hc := (B.error_smooth.contDiffAt (B.open_set.mem_nhds hp)).differentiableAt (by simp)
  rw [diff,he.fderiv_eq]
  exact DFunLike.congr_fun ((((hm.hasFDerivAt.comp p hasFDerivAt_fst).clm_apply
    hasFDerivAt_snd).add hc.hasFDerivAt).fderiv) v

theorem horizontal_X : Fast (horizontal B.X) B.M := by
  have hm := Fast.curve (B.M_smooth.contDiffAt (B.op.mem_nhds B.zero))
  have hh := hm.add B.error_fast.horizontal
  simp only [add_zero] at hh
  refine hh.left (Tail.all fun z hz => ?_)
  filter_upwards [B.open_set.eventually_mem (B.mem hz)] with p hp
  apply ContinuousLinearMap.ext
  intro v
  change diff (0,v) B.X p = B.M p.1 v + diff (0,v) B.error p
  simp [B.diff_X hp]

theorem turn_X {L : Space → Ambient →L[ℝ] V} (h : Fast L (fun _ => 0)) :
    Fast (fun p => L p (turn B.X p)) (fun _ => 0) := by
  have hs : ContDiffAt ℝ ∞ (deriv B.M) 0 :=
    ((B.M_smooth.contDiffAt (B.op.mem_nhds B.zero)).fderiv_right
      (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hk := h.clm_comp (Fast.curve hs)
  have he := h.clm_apply B.error_fast.turn
  simp only [ContinuousLinearMap.zero_comp,zero_apply] at hk he
  have hh := hk.label.add he
  simp only [add_zero] at hh
  refine hh.left (Tail.all fun z hz => ?_)
  filter_upwards [B.open_set.eventually_mem (B.mem hz)] with p hp
  rw [turn,B.diff_X hp]
  simp only [map_zero,zero_add,map_add]
  rfl

end ArcChart
end Curvature.Initial.AngularDecay
