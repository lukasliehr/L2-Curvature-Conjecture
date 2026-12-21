import Curvature.Geometry.MaximalSlab.Causal
import Curvature.Geometry.MaximalSlab.Intrinsic

/-!
# Rescaling all fields of a maximal slab

At corresponding times the defining predicates for the two fibres
are equal. Transport their charted spaces along that equality. This
retains every original spatial chart, at both ends as well as inside.

See `st:global-maximal:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Orbit)

local notation "A" => 𝓡∂ 4
local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)

section Cast
variable {L L' : M → Prop} (e : L = L') [ChartedSpace X (Subtype L')]

@[implicit_reducible] def transferCharts : ChartedSpace X (Subtype L) := by
  subst L
  assumption

variable [IsManifold 𝓘(ℝ,X) ∞ (Subtype L')]

omit [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
theorem transferManifold : letI := transferCharts e
    IsManifold S ∞ (Subtype L) := by
  subst L
  exact inferInstanceAs (IsManifold S ∞ (Subtype L'))

theorem transferLevel {hg : IsLorentzian A g} (H : Level hg t L') :
    letI := transferCharts e
    letI := transferManifold e
    Level hg t L := by
  subst L
  exact H

def transferDiffeo : letI := transferCharts e
    Subtype L ≃ₘ^∞⟮S,S⟯ Subtype L' := by
  subst L
  exact Diffeomorph.refl S (Subtype L') ∞

omit [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] [IsManifold 𝓘(ℝ,X) ∞ (Subtype L')] in
theorem transfer_apply (q : Subtype L) :
    letI := transferCharts e
    (transferDiffeo e q).val = q.val := by
  subst L
  rfl

end Cast

variable (c : ℝ) {r : ℝ} (hr : 0 < r)

@[implicit_reducible] def scaleCharts (u : h.times c hr) :
    ChartedSpace X (Leaf (h.times c hr) (scaleClock t c r) u) :=
  transferCharts (h.predicate c hr u)

theorem scaleManifold (u : h.times c hr) :
    letI := h.scaleCharts c hr
    IsManifold S ∞ (Leaf (h.times c hr) (scaleClock t c r) u) :=
  transferManifold (h.predicate c hr u)

def relabel (u : h.times c hr) :
    letI := h.scaleCharts c hr
    Leaf (h.times c hr) (scaleClock t c r) u ≃ₘ^∞⟮S,S⟯ Leaf J t ((h.index c hr).symm u) :=
  transferDiffeo (h.predicate c hr u)

theorem relabel_apply (u : h.times c hr) (q : Leaf (h.times c hr) (scaleClock t c r) u) :
    letI := h.scaleCharts c hr
    (h.relabel c hr u q).val = q.val :=
  transfer_apply (h.predicate c hr u) q

theorem scale_second (s : J) :
    Hypersurface.secondForm S A (h.metric.rescale hr).toSmoothMetric (inclusion J t s)
      (fun p => normal A ((r^2)⁻¹ • g) (scaleClock t c r) p.val) =
      r⁻¹ • (h.spacelike s).k := by
  have he : normal A ((r^2)⁻¹ • g) (scaleClock t c r) = r • normal A g t :=
    funext (h.normal_scale c hr)
  rw [he]
  exact (h.spacelike s).second_scale hr

theorem scale_trace (s : J) (p : Leaf J t s) :
    Initial.trace ((h.spacelike s).rescale hr).spatial ((h.spacelike s).rescale hr).k p =
      r * Initial.trace (h.level s).spatial (h.spacelike s).k p := by
  rw [(h.spacelike s).second_scale hr]
  exact trace_scale (h.level s).spatial hr ((h.spacelike s).rescale hr).spatial _ _

theorem level_scale (s : J) :
    Level (h.metric.rescale hr) (scaleClock t c r) (fun q => t q = s.val) := by
  let B := h.spacelike s
  refine ⟨(h.level s).smooth,(B.rescale hr).spatial,
    complete_scale (h.level s).spatial hr (B.rescale hr).spatial (h.level s).complete,?_,?_⟩
  · intro p
    have H := h.scale_trace hr s p
    have he : Initial.trace (h.level s).spatial (h.spacelike s).k p = 0 := (h.level s).maximal p
    rw [he,mul_zero,(h.spacelike s).second_scale hr,← h.scale_second c hr] at H
    exact H
  · intro ε hε
    obtain ⟨K,hK,H⟩ := (h.level s).normalized ε hε
    exact ⟨K,hK,fun p hp => by rw [h.lapse_scale c hr]; exact H p hp⟩

theorem rescale :
    letI := h.scaleCharts c hr
    letI := h.scaleManifold c hr
    MaximalSlab ((r^2)⁻¹ • g) (h.times c hr) (scaleClock t c r) ((a-c)/r) ((b-c)/r)
      (o.rescale hr) := by
  letI := h.scaleCharts c hr
  letI := h.scaleManifold c hr
  refine ⟨rfl,h.atlas,h.metric.rescale hr,?_,h.smooth_scaleClock c r,h.times_range c hr,
    fun p => (h.clockSquare_scale c hr p).trans_lt (h.timelike p),h.past_scale c hr,
    fun u => transferLevel (h.predicate c hr u) (h.level_scale c hr ((h.index c hr).symm u)),
    h.cauchy_scale c hr,fun p => ?_⟩
  · have H : (h.metric.rescale hr).ricciJet 0 = h.metric.ricciJet 0 :=
      (h.metric.connection_scaling (by positivity : 0 < (r^2)⁻¹)).2.2.2.2
    exact fun p => (congrFun H p).trans (h.vacuum p)
  · obtain ⟨γ,hp,H⟩ := h.curve_scale c hr p
    exact ⟨γ,hp,H.path,H.velocity⟩

end Curvature.MaximalSlab
