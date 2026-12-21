import Curvature.Initial.GraphExtension.Open

/-!
# Ambient fields on the added half-space

The image contains the entire half-space below the old initial
plane. Its inverse time is vertical height, and the lapse and
normal are constant in an ambient neighbourhood of each point.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.GraphExtension

open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ speed slope strip vertical horizontal point)
open RicciCoordinates (form grad)
open Sobolev (axis)

variable {b c : ℝ} {g k : Field} {f : Label → ℝ} {s : ℝ} {x : Ambient}

theorem below (hs : s < -2) (y : Plane) : plus f (s,y) = s := if_pos hs

theorem speed_below (hs : s < -2) (y : Plane) : speed (plus f) (s,y) = 1 := by
  have he : (fun t => plus f (t,y)) =ᶠ[𝓝 s] id :=
    (gt_mem_nhds hs : ∀ᶠ t in 𝓝 s, t < -2).mono fun _ ht => below ht y
  exact he.deriv_eq.trans (deriv_id _)

theorem graph_below (hx : vertical x < -2) :
    Φ (plus f) (vertical x,horizontal x) = x :=
  (Continuity.Flat.position (below hx) _).trans (Graph.point_split x)

structure Flat (c : ℝ) (g k : Field) (f : Label → ℝ) (x : Ambient) : Prop where
  mem : x ∈ U c f
  time : Graph.phase 0 (Iio c) f x = vertical x
  metric : g x = 1
  tensor : k x = 0
  unit : lapse c g f x = 1
  up : normal c g f x = axis (Fin.last 2)
  second_zero : ∀ v w, second c g f x v w = 0
  theta_zero : theta c g f x = 0
  gauss_zero : gauss c g f x = 0
  Na_zero : Na c g f x = 0

namespace Chart
variable (h : Chart g k b c (plus f))
include h

theorem below_time (hx : vertical x < -2) : (vertical x,horizontal x) ∈ strip (Iio c) :=
  ⟨show vertical x < c by linarith [h.before,h.lower],trivial⟩

theorem below_lapse (hx : vertical x < -2) : lapse c g (plus f) x = 1 := by
  have he := h.lapse_value (h.below_time hx)
  rw [graph_below hx,Continuity.a,speed_below hx,
    Continuity.Flat.weight_one h.prepared (by linarith : vertical x ≤ -1) (below hx),div_one] at he
  exact he

theorem below_normal (hx : vertical x < -2) :
    normal c g (plus f) x = axis (Fin.last 2) := by
  have he := h.normal_value (h.below_time hx)
  rw [graph_below hx,Continuity.Flat.normal_axis h.prepared
    (by linarith : vertical x ≤ -1) (below hx)] at he
  exact he

theorem below_gauss (hx : vertical x < -2) : gauss c g (plus f) x = 0 := by
  have he := h.gauss_value (h.below_time hx)
  have hg (y : Plane) : Graph.metric g (plus f) (vertical x,y) = 1 :=
    Continuity.Flat.metric_one h.prepared (by linarith) (below hx) y
  rw [graph_below hx] at he
  rw [he,Continuity.gauss]
  simp only [hg,Continuity.Flat.scalar_flat,mul_zero]

theorem below_covD (hx : vertical x < -2) (v : Ambient) : covD c g (plus f) x v = 0 := by
  have he : normal c g (plus f) =ᶠ[𝓝 x] fun _ => axis (Fin.last 2) :=
    (vertical.continuous.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hz => h.below_normal hz
  have hh : 1 ≤ ‖x‖ := by
    simpa only [Graph.point_split] using Continuity.Flat.lower
      (by linarith : vertical x ≤ -1) (horizontal x)
  rw [covD,he.fderiv_eq,fderiv_const_apply,zero_apply,zero_add,Continuity.Flat.grad_zero h.prepared hh]
  ext i
  simp [Graph.connection,RicciCoordinates.G,RicciCoordinates.L]

theorem flat (hx : vertical x < -2) : Flat c g k (plus f) x := by
  have hh : 1 ≤ ‖x‖ := by
    simpa only [Graph.point_split] using Continuity.Flat.lower
      (by linarith : vertical x ≤ -1) (horizontal x)
  have hs (v w : Ambient) : second c g (plus f) x v w = 0 := by
    rw [second,h.below_covD hx,map_zero,zero_apply]
  obtain ⟨hg,hk⟩ := h.prepared.exterior_closed _ hh
  refine ⟨⟨_,h.below_time hx,graph_below hx⟩,?_,hg,hk,h.below_lapse hx,h.below_normal hx,
    hs,PiLp.ext fun _ => hs _ _,h.below_gauss hx,?_⟩
  · have he := h.rising.time.phase_apply h.rising.positive 0 (h.below_time hx)
    rw [graph_below hx,zero_add] at he
    exact he
  · have he : lapse c g (plus f) =ᶠ[𝓝 x] fun _ => 1 :=
      (vertical.continuous.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hz => h.below_lapse hz
    rw [Na,he.fderiv_eq,fderiv_const_apply,zero_apply]

end Chart
end Curvature.Initial.GraphExtension
