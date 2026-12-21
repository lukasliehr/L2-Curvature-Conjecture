import Curvature.Initial.Local.Ambient
import Curvature.Parabolic.Graph.Identities

/-!
# The phase of the initial graph

Lemma 44.2 (`st:initial-local:phase`). Use the unshifted inverse
time. The unit normal here is the normalized gradient of the inverse
time pulled back by the graph. The derivative defining its level
second form acts in the ambient manifold along the map.
-/

open Filter Set Manifold
open scoped Topology Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Manifold
noncomputable section

namespace Curvature.Initial.Local
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ strip speed phase metricGradient
  gradientLength slope q weight theta mean rhs labels curvatureDefect phaseEquation X)
open Sobolev (axis)

variable {J : Set ℝ} {f : Label → ℝ} {g k : Field} {R : ℝ} {w : Label}

def phaseNormal (g : Field) (J : Set ℝ) (f : Label → ℝ) (w : Label) :=
  Graph.lapse g J f (speed f) (Φ f w) • metricGradient g (phase 0 J f) (Φ f w)

def levelForm (d : SmoothData g k) (J : Set ℝ) (f : Label → ℝ) (w : Label) :
    RicciCoordinates.Mat 2 :=
  Matrix.of fun i j => ambient g (Φ f w)
    (AlongMap.D d.riemannian.toSmoothMetric (0,axis i)
      (Temporal.Interior.vector (Φ f) (phaseNormal g J f)) w) (X (slope f w) j)

theorem level_form (d : SmoothData g k) (h : Graph.Rising J f) (hw : w ∈ strip J) :
    levelForm d J f w = theta g f w ∧
    Graph.trace (Graph.metric g f w) (levelForm d J f w) = mean g f w := by
  suffices he : levelForm d J f w = theta g f w from ⟨he,by rw [he]; rfl⟩
  have hn : phaseNormal g J f =ᶠ[𝓝 w] Graph.normal g f :=
    (h.open_strip.eventually_mem hw).mono fun _ hv => h.normal_phase 0 d.positive hv
  ext i j
  refine Eq.trans ?_ (d.second_form h.spatial hw i j)
  have he : AlongMap.D d.riemannian.toSmoothMetric (0,axis i)
      (Temporal.Interior.vector (Φ f) (phaseNormal g J f)) w =
      AlongMap.D d.riemannian.toSmoothMetric (0,axis i)
        (Temporal.Interior.vector (Φ f) (Graph.normal g f)) w := by
    rw [Temporal.Interior.D_model d.patch.chart,Temporal.Interior.D_model d.patch.chart]
    change AlongMap.coordinateD _ _ _ (phaseNormal g J f) w =
      AlongMap.coordinateD _ _ _ (Graph.normal g f) w
    rw [AlongMap.coordinateD,AlongMap.coordinateD,(AlongMap.part_germ _ hn).eq_of_nhds,hn.eq_of_nhds]
  simp only [levelForm,Matrix.of_apply,he]

theorem phase_graph (d : Graph.Data R g k) (h : Graph.Rising J f) :
    IsOpen (Graph.image J f) ∧ BijOn (Φ f) (strip J) (Graph.image J f) ∧
    ContDiffOn ℝ ∞ (Φ f) (strip J) ∧
    ContDiffOn ℝ ∞ (labels J f) (Graph.image J f) ∧
    ContDiffOn ℝ ∞ (phase 0 J f) (Graph.image J f) ∧
    (∀ x ∈ Graph.image J f, fderiv ℝ (phase 0 J f) x ≠ 0) ∧
    (∀ t ∈ J, {x ∈ Graph.image J f | phase 0 J f x = t} = range (fun y => Φ f (t,y))) ∧
    (∀ z ∈ strip J,
      (∀ v, fderiv ℝ (phase 0 J f) (Φ f z) v = (speed f z)⁻¹ * ⟪q (slope f z),v⟫) ∧
      Graph.lapse g J f (speed f) (Φ f z) = (gradientLength g (phase 0 J f) (Φ f z))⁻¹ ∧
      Graph.lapse g J f (speed f) (Φ f z) = speed f z / weight g f z ∧
      metricGradient g (phase 0 J f) (Φ f z) =
        (Graph.lapse g J f (speed f) (Φ f z))⁻¹ • Graph.normal g f z ∧
      weight g f z * (curvatureDefect g k f z - 1 + Graph.lapse g J f (speed f) (Φ f z)) =
        speed f z - rhs g k f z) ∧
    (Graph.equation g k J f (speed f) ↔ phaseEquation g k J f) := by
  refine ⟨h.open_image,(h.time.injective h.positive).bijOn_image,h.smooth_Φ,h.smooth_labels,
    h.smooth_phase 0,fun _ hx => h.phase_regular 0 hx,?_,fun z hz =>
    ⟨h.derivative_phase 0 hz,h.lapse_length 0 d.positive hz,h.lapse_value g hz,
      h.gradient 0 d.positive hz,h.identity d hz⟩,h.equivalent d⟩
  intro t ht
  simpa only [zero_add] using h.time.level h.positive 0 t ht

end Curvature.Initial.Local
