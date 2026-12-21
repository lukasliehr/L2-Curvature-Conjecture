import Curvature.Initial.GraphExtension.Core
import Curvature.Initial.Continuity.Flat.Fields
import Curvature.Initial.Local.Maximal.Phase

/-!
# Adjoining a flat collar before the initial plane

On the entire open set of times less than minus one the extended
height is affine. The overlap with the original interior therefore
contains a neighbourhood of the seam. The graph equation holds
on both open pieces, including at the former initial time.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.GraphExtension

open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ speed slope hessian rhs strip)
open Continuity (Incoming times box region)
open Continuity.Flat (rhs_one)

def plus (f : Label → ℝ) (w : Label) := if w.1 < -2 then w.1 else f w

variable {b c s : ℝ} {S : WithTop ℝ} {g k : Field} {f : Label → ℝ}

theorem plus_at (hs : -2 ≤ s) (y : Plane) : plus f (s,y) = f (s,y) := if_neg hs.not_gt

theorem Phi_at (hs : -2 ≤ s) (y : Plane) : Φ (plus f) (s,y) = Φ f (s,y) :=
  congrArg (Graph.point y) (plus_at hs y)

theorem slope_at (hs : -2 ≤ s) (y : Plane) : slope (plus f) (s,y) = slope f (s,y) :=
  Local.Maximal.slice_slope (plus_at hs) y

theorem hessian_at (hs : -2 ≤ s) (y : Plane) :
    hessian (plus f) (s,y) = hessian f (s,y) := by
  ext i j
  simp only [hessian,Matrix.of_apply,Graph.spatial,plus_at hs]

theorem rhs_at (hs : -2 ≤ s) (y : Plane) : rhs g k (plus f) (s,y) = rhs g k f (s,y) := by
  simp only [rhs,Graph.metric,Graph.source,Phi_at hs,slope_at hs,hessian_at hs]

theorem region_eq : region b (plus f) = region b f := by
  unfold region Graph.image
  exact Set.EqOn.image_eq (fun z hz => Phi_at hz.1.1 z.2)

variable (u : Incoming g k S)
    (hflat : ∀ t ∈ times (-1), ∀ y, u.solution.f (t,y) = t)

include hflat in
theorem affine (hs : s ≤ -1) (y : Plane) : plus u.solution.f (s,y) = s := by
  rcases lt_or_ge s (-2) with ht|ht
  · exact if_pos ht
  exact (plus_at ht y).trans (hflat _ ⟨ht,hs⟩ y)

include hflat in
theorem affine_near {w : Label} (hw : w.1 < -1) :
    plus u.solution.f =ᶠ[𝓝 w] Prod.fst := by
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hw)] with z hz
  exact affine u hflat hz.le z.2

include hflat in
theorem affine_speed (hs : s < -1) (y : Plane) : speed (plus u.solution.f) (s,y) = 1 := by
  have he : (fun t => plus u.solution.f (t,y)) =ᶠ[𝓝 s] id :=
    (gt_mem_nhds hs : ∀ᶠ t in 𝓝 s, t < -1).mono fun _ ht => affine u hflat ht.le y
  exact he.deriv_eq.trans (deriv_id _)

theorem interior_time (hs : -2 < s) (ht : s < c) (hc : (c:WithTop ℝ) < S) :
    s ∈ interior (Continuation.domain (-2) S) :=
  interior_maximal (show Ioo (-2) c ⊆ Continuation.domain (-2) S from fun _ hz =>
    ⟨hz.1.le,(WithTop.coe_lt_coe.mpr hz.2).trans hc⟩) isOpen_Ioo ⟨hs,ht⟩

theorem interior_speed (hs : -2 < s) (ht : s < c) (hc : (c:WithTop ℝ) < S) (y : Plane) :
    speed (plus u.solution.f) (s,y) = u.solution.dt (s,y) := by
  have he : (fun t => plus u.solution.f (t,y)) =ᶠ[𝓝 s] fun t => u.solution.f (t,y) :=
    (lt_mem_nhds hs : ∀ᶠ t in 𝓝 s, -2 < t).mono fun _ ht => plus_at ht.le y
  exact he.deriv_eq.trans (u.speed_eq (z := (s,y)) ⟨interior_time hs ht hc,trivial⟩)

include hflat in
theorem rising (hc : (c:WithTop ℝ) < S) : Graph.Rising (Iio c) (plus u.solution.f) := by
  refine ⟨isOpen_Iio,ordConnected_Iio,?_,?_⟩
  · intro w hw
    by_cases hw' : w.1 < -1
    · exact (contDiffAt_fst.congr_of_eventuallyEq (affine_near u hflat hw')).contDiffWithinAt
    have hs : -2 < w.1 := by linarith
    have hi := interior_time hs hw.1 hc
    have hu := u.rising.smooth.contDiffAt
      (u.rising.open_strip.mem_nhds (show w ∈ strip (interior (Continuation.domain (-2) S)) from
        ⟨hi,trivial⟩))
    refine (hu.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact plus_at hz.le z.2
  · rintro ⟨s,y⟩ hw
    by_cases hs : s < -1
    · rw [affine_speed u hflat hs]
      exact one_pos
    have ht : -2 < s := by linarith
    rw [interior_speed u ht hw.1 hc]
    exact u.speed s (interior_subset (interior_time ht hw.1 hc)) y

include hflat in
theorem equation (hd : Local.Prepared 1 g k) (hc : (c:WithTop ℝ) < S) :
    Graph.equation g k (Iio c) (plus u.solution.f) (speed (plus u.solution.f)) := by
  rintro ⟨s,y⟩ hw
  by_cases hs : s < -1
  · exact (affine_speed u hflat hs y).trans (rhs_one hd hs.le (affine u hflat hs.le) y).symm
  have ht : -2 < s := by linarith
  rw [interior_speed u ht hw.1 hc,rhs_at ht.le]
  exact u.solution.equation_at (interior_subset (interior_time ht hw.1 hc)) y

include hflat in
theorem extended_speed (hd : Local.Prepared 1 g k) (hs : s ∈ Continuation.domain (-2) S)
    (y : Plane) : speed (plus u.solution.f) (s,y) = u.solution.dt (s,y) := by
  obtain ⟨c,ht,hc⟩ := Local.Maximal.later hs.2
  exact ((equation u hflat hd hc (show (s,y) ∈ strip (Iio c) from ⟨ht,trivial⟩)).trans
    (rhs_at hs.1 y)).trans (u.solution.equation_at hs y).symm

end Curvature.Initial.GraphExtension
