import Curvature.Initial.GraphExtension.Smooth
import Curvature.Initial.GraphExtension.Open
import Curvature.Initial.Continuity.Trace

/-!
# Restriction of the open geometry to the prescribed closed strip

Both endpoints require the differential of a pullback on the
original strip. The positive length gives a unique differential,
so these coincide with the ambient derivatives of the extension.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.GraphExtension

open Parabolic
open Parabolic.Graph (Field Plane Ambient Label Φ speed slope strip)
open Continuity (box times region Prefix)
open Sobolev (axis)

variable {b c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}

def mean (c : ℝ) (g : Field) (f : Label → ℝ) (x : Ambient) :=
  ∑ i, second c g f x (Continuity.frame (g x) i) (Continuity.frame (g x) i)

structure Agreement (c : ℝ) (g : Field) (h : Prefix b f dt) : Prop where
  lapse : ∀ w ∈ box b, GraphExtension.lapse c g (plus f) (Φ f w) = Continuity.a g f dt w
  normal : ∀ w ∈ box b, GraphExtension.normal c g (plus f) (Φ f w) = Graph.normal g f w
  gauss : ∀ w ∈ box b, GraphExtension.gauss c g (plus f) (Φ f w) = Continuity.gauss g f w
  Na : ∀ w ∈ box b, GraphExtension.Na c g (plus f) (Φ f w) = Continuity.Na h.cap g f dt w
  second : ∀ w ∈ box b, ∀ v z, GraphExtension.second c g (plus f) (Φ f w) v z =
    Continuity.thetaExt h.cap g f dt w v z
  mean : ∀ w ∈ box b, GraphExtension.mean c g (plus f) (Φ f w) = Graph.mean g f w

namespace Chart

variable (h : Chart g k b c (plus f)) (hp : Prefix b f dt)
    (he : EqOn (speed (plus f)) dt (box b))
include h

theorem maps_original : MapsTo (Φ f) (box b) (U c (plus f)) := by
  rintro ⟨s,y⟩ hw
  rw [← Phi_at hw.1.1]
  exact h.maps (h.subset hw)

theorem normal_at (hw : w ∈ box b) :
    normal c g (plus f) (Φ f w) = Graph.normal g f w := by
  obtain ⟨s,y⟩ := w
  rw [← Phi_at hw.1.1,h.normal_value (h.subset hw)]
  simp only [Graph.normal,Phi_at hw.1.1,slope_at hw.1.1]

theorem gauss_at (hw : w ∈ box b) :
    gauss c g (plus f) (Φ f w) = Continuity.gauss g f w := by
  obtain ⟨s,y⟩ := w
  rw [← Phi_at hw.1.1,h.gauss_value (h.subset hw)]
  simp only [Continuity.gauss,Graph.metric,Phi_at hw.1.1,slope_at hw.1.1]

include he in
theorem lapse_at (hw : w ∈ box b) :
    lapse c g (plus f) (Φ f w) = Continuity.a g f dt w := by
  obtain ⟨s,y⟩ := w
  rw [← Phi_at hw.1.1,h.lapse_value (h.subset hw),Continuity.a,he hw]
  simp only [Continuity.a,Graph.weight,Phi_at hw.1.1,slope_at hw.1.1]

theorem projection_at (hw : w ∈ box b) (v : Ambient) :
    projection c g (plus f) (Φ f w) v = Continuity.projection g f w v := by
  rw [projection,h.normal_at hw]
  rfl

theorem covD_at (hw : w ∈ box b) (v : Ambient) :
    covD c g (plus f) (Φ f w) v = Continuity.covVector hp.cap g f dt (Graph.normal g f) w v := by
  have hn := (h.smooth_normal.contDiffAt (h.open_U.mem_nhds
    (h.maps_original hw))).differentiableAt (by simp)
  have hc := (hp.smooth_normal h.prepared.metric h.prepared.positive).differentiableOn
    (by simp) _ (Continuity.box_mono hp.le_cap hw)
  have hh : EqOn (Graph.normal g f) (normal c g (plus f) ∘ Φ f) (box b) :=
    fun _ hz => (h.normal_at hz).symm
  rw [covD,Continuity.covVector,hp.cartesian_eq hw v hn hh
    (by linarith [h.lower]) hc,h.normal_at hw]
  rfl

theorem second_at (hw : w ∈ box b) (v z : Ambient) :
    second c g (plus f) (Φ f w) v z = Continuity.thetaExt hp.cap g f dt w v z := by
  rw [second,h.projection_at hw,h.projection_at hw,h.covD_at hp hw]
  rfl

include he in
theorem Na_at (hw : w ∈ box b) :
    Na c g (plus f) (Φ f w) = Continuity.Na hp.cap g f dt w := by
  have hn := (h.smooth_lapse.contDiffAt (h.open_U.mem_nhds
    (h.maps_original hw))).differentiableAt (by simp)
  have hc := (hp.smooth_a h.prepared.metric h.prepared.positive).differentiableOn
    (by simp) _ (Continuity.box_mono hp.le_cap hw)
  have hh : EqOn (Continuity.a g f dt) (lapse c g (plus f) ∘ Φ f) (box b) :=
    fun _ hz => (h.lapse_at he hz).symm
  rw [Na,Continuity.Na,hp.cartesian_eq hw _ hn hh (by linarith [h.lower]) hc,h.normal_at hw]

include he in
theorem agreement : Agreement c g hp := by
  refine ⟨fun _ hw => h.lapse_at he hw,fun _ hw => h.normal_at hw,fun _ hw => h.gauss_at hw,
    fun _ hw => h.Na_at hp he hw,fun _ hw => h.second_at hp hw,?_⟩
  intro w hw
  rw [← hp.mean_eq (Local.of_radius h.prepared.toData) hw,mean,Continuity.meanExt]
  exact Finset.sum_congr rfl fun _ _ => h.second_at hp hw _ _

end Chart

end Curvature.Initial.GraphExtension
