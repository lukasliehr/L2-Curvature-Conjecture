import Curvature.Geometry.IsometricPullbacks.Distance
import Curvature.Geometry.TimeCut.LeafGeometry
import Curvature.Showcase.Causal.Cauchy
import Curvature.Showcase.Coordinates.Slice
import Curvature.Showcase.Ends.Atlas
import Curvature.Showcase.Product.Represents
import Curvature.Showcase.Spacetime.Vacuum
import Curvature.Terminal.Collar.Copy

/-!
# A development of the library from a development of the showcase

The spacetime `[0,T] × S` of a development of the showcase is a vacuum spacetime. Its leaves are
complete and maximal, and the lapse tends to one on every leaf, since the identity
parametrization is an isometry of `(S, g_t)` onto the leaf which preserves the second forms. The
leaves are Cauchy, since causal curves converge at the ends of their time intervals, and the ends
`φ_t` are end atlases near every time. Hence the spacetime is a smooth admissible development of
the same datum, with the same fields in the labels.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Showcase.Product

open Temporal (Leaf)
open Terminal.Collar (clock leafCharts leafManifold points span)
open Terminal.ShiftedMetric (model)

attribute [local instance] Time.Domain.charts Time.Domain.manifold leafCharts leafManifold

universe u

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {D : InitialData.{u}} {T : ℝ} (E : Development D T) (hT : 0 < T)

/-- The labels as a diffeomorphism onto the leaf at the time `s`. -/
def leafLabels (s : (span hT).toDomain) :
    D.S ≃ₘ^∞⟮𝓘₃,𝓘₃⟯ Leaf (span hT).toDomain (clock (span hT).toDomain D.S) s :=
  ((fields E hT).parametrization s).diffeo (fields E hT).space s

theorem leafLabels_metric (s : (span hT).toDomain) : (E.g s.val).inner =
    inducedField 𝓘₃ 𝓘₃ (leafLabels E hT s)
      (inducedField 𝓘₃ model (Temporal.inclusion _ _ s) (fields E hT).metric) :=
  ((represents E hT s).metric s.val s.property).symm.trans
    (((fields E hT).parametrization s).metric_pullback (fields E hT).space s)

theorem leafLabels_second (s : (span hT).toDomain) : E.k s.val =
    inducedField 𝓘₃ 𝓘₃ (leafLabels E hT s) ((fields E hT).space.spacelike s).k :=
  ((represents E hT s).second s.val s.property).symm.trans
    (((fields E hT).parametrization s).second_pullback (fields E hT).space s)

theorem leaf_complete (s : (span hT).toDomain) :
    ((fields E hT).space.slab.slice_metric s).LengthComplete :=
  (IsometricPullback.complete_iff (leafLabels E hT s) (isRiemannian (E.g s.val))
    ((fields E hT).space.slab.slice_metric s) (leafLabels_metric E hT s).symm).mp
      ((complete_iff (E.g s.val) (isRiemannian (E.g s.val))).mp (E.complete s.val s.property))

theorem leaf_maximal (s : (span hT).toDomain)
    (p : Leaf (span hT).toDomain (clock (span hT).toDomain D.S) s) :
    Initial.trace ((fields E hT).space.slab.slice_metric s)
      ((fields E hT).space.spacelike s).k p = 0 := by
  obtain ⟨x,rfl⟩ := (leafLabels E hT s).surjective p
  refine (Initial.trace_pullback (leafLabels E hT s) (isRiemannian (E.g s.val))
    ((fields E hT).space.slab.slice_metric s) (leafLabels_metric E hT s)
    (leafLabels_second E hT s) x).symm.trans ?_
  exact (trace_eq (E.g s.val) (isRiemannian (E.g s.val)) (E.k s.val) x).symm.trans
    (E.maximal s.val s.property x)

theorem leaf_lapse (s : (span hT).toDomain) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : Set (Leaf (span hT).toDomain (clock (span hT).toDomain D.S) s), IsCompact B ∧
      ∀ p : Leaf (span hT).toDomain (clock (span hT).toDomain D.S) s, p ∉ B →
        |lapse model (fields E hT).metric (clock (span hT).toDomain D.S) p.val - 1| < ε := by
  obtain ⟨B,hB,hout⟩ := mem_cocompact.mp
    ((E.lapse s.val s.property) (Metric.ball_mem_nhds (1:ℝ) hε))
  refine ⟨leafLabels E hT s '' B,hB.image (leafLabels E hT s).continuous,fun p hp => ?_⟩
  obtain ⟨x,rfl⟩ := (leafLabels E hT s).surjective p
  have h : E.n s.val x ∈ Metric.ball (1:ℝ) ε := hout fun hx => hp ⟨x,hx,rfl⟩
  have hl := (represents E hT s).lapse s.val s.property x
  change |lapse model (fields E hT).metric (clock (span hT).toDomain D.S)
    (points s (s.val,x)) - 1| < ε
  rw [hl]
  exact h

end Curvature.Showcase.Product

namespace Curvature.Showcase

open Product (fields leaf_complete leaf_lapse leaf_maximal represents)
open Terminal.Collar (Labelled clock clock_smooth leafCharts leafManifold points span)
open Terminal.ShiftedMetric (model)

attribute [local instance] Time.Domain.charts Time.Domain.manifold leafCharts leafManifold

universe u

/-- For every development of the showcase there is a smooth admissible development of the library
with the same data, the same time interval and the same lapse, metrics and second forms in the
labels. Its spacetime is the manifold `[0,T] × S` with the metric `-n² dt² + g_t`. -/
theorem exists_matching {D : InitialData.{u}} (h : D.Good) {T : ℝ} (hT : 0 < T)
    (E : Development D T) :
    ∃ 𝒟 : SmoothDevelopment.{u,0,0,u} (D.toMaximal h), Matches E 𝒟 := by
  let a : (span hT).toDomain := ⟨0,(span hT).zero⟩
  have R := represents E hT a
  have L : Labelled model (fields E hT).metric (span hT).toDomain
      (clock (span hT).toDomain D.S) (points a) := {
    space := (fields E hT).space
    product := (fields E hT).product a
    vacuum := (R.vacuum_iff clock_smooth hT).mpr E.vacuum
    cauchy := R.cauchy_of_limits E.cauchy
    complete := leaf_complete E hT
    maximal := leaf_maximal E hT
    asymptotic := leaf_lapse E hT
    ends := R.endAtlas_of_flat E.flat }
  have hg : L.parametrization.metric 0 = (D.toMaximal h).g :=
    (R.metric 0 a.property).trans (congrArg (fun g => g.inner) E.initial.1)
  have hk : L.parametrization.second L.space 0 = (D.toMaximal h).k :=
    (R.second 0 a.property).trans E.initial.2
  have dev := L.development (D := D.toMaximal h) hg hk
  letI : MeasurableSpace ((span hT).toDomain × D.S) := borel _
  haveI : BorelSpace ((span hT).toDomain × D.S) := ⟨rfl⟩
  exact ⟨{
    E := ℝ × E3
    H := ModelProd Time.HalfLine E3
    M := (span hT).toDomain × D.S
    I := model
    J := span hT
    g := (fields E hT).metric
    t := clock (span hT).toDomain D.S
    ι := fun x => points a (0,x)
    F := points a
    dev := dev
    clock := clock_smooth
    admissible := L.ends },R⟩

end Curvature.Showcase
