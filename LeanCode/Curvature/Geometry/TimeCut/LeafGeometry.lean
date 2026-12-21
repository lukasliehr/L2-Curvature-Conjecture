import Curvature.Geometry.TimeCut.LeafGeometry.Labels
import Curvature.Geometry.TimeCut.LeafGeometry.Distance

/-!
# Maximal leaf geometry under an initial-labelled restriction

For `st:main:development`, the trace of the second form can be
computed in any frame. Transport such a frame by the differential
of the label diffeomorphism. The same two labelled tensors occur
on either side of the time cut.
-/

open Filter Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature
open Harmonic (X)
open Temporal (Leaf Parametrization)

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,X)

theorem Initial.trace_pullback {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace X N] [IsManifold S ∞ M] [IsManifold S ∞ N]
    {f u : BilinearField S N} {g v : BilinearField S M} (e : Diffeomorph S S N M ∞)
    (hf : IsRiemannian S f) (hg : IsRiemannian S g)
    (he : f = inducedField S S e g) (hu : u = inducedField S S e v) (p : N) :
    Initial.trace hf u p = Initial.trace hg v (e p) := by
  letI := tangent_finite S p
  let b := finBasis ℝ (TangentSpace S p)
  let L := (e.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv
  rw [Initial.trace_components _ _ b,Initial.trace_components _ _ (b.map L)]
  subst f
  subst u
  rfl

private theorem trace_congr {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold S ∞ N] {f g u v : BilinearField S N}
    (hf : IsRiemannian S f) (hg : IsRiemannian S g) (he : f = g) (hu : u = v) (p : N) :
    Initial.trace hf u p = Initial.trace hg v p := by
  subst f
  subst u
  rfl

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [IsManifold S ∞ N] {F : ℝ × N → M}

theorem Temporal.Parametrization.mean_leaf (P : Parametrization I g J t F)
    (h : Temporal.Space I g J t) (s : J) (x : N) :
    P.mean h s x = Initial.trace (h.slab.slice_metric s) (h.spacelike s).k (P.map s x) :=
  Initial.trace_pullback (P.diffeo h s) (P.riemannian h s) (h.slab.slice_metric s)
    (P.metric_pullback h s) (P.second_pullback h s) x

namespace TimeCut.Structure

variable (C : Structure I t K) (h : Temporal.Space I g J t) (P : Parametrization I g J t F)
    (hK : K.carrier ⊆ J.carrier)

include h P

theorem label_mean (s : K) (x : N) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    letI := leafManifold (t := t) hK
    (C.parametrization h P hK).mean (C.temporalSpace h hK) s x =
      P.mean h (K.inclusion hK s) x := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  let D := C.temporalSpace h hK
  let Q := C.parametrization h P hK
  exact trace_congr (Q.riemannian D s) (P.riemannian h (K.inclusion hK s))
    (C.label_metric h P hK s) (C.label_second h P hK s) x

theorem leaf_trace (s : K) (p : Leaf K (restricted t K) s) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    letI := leafManifold (t := t) hK
    let D := C.temporalSpace h hK
    Initial.trace (D.slab.slice_metric s) (D.spacelike s).k p =
      Initial.trace (h.slab.slice_metric (K.inclusion hK s)) (h.spacelike (K.inclusion hK s)).k
        (leafDiffeomorph hK s p) := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  let D := C.temporalSpace h hK
  let Q := C.parametrization h P hK
  obtain ⟨x,rfl⟩ := (Q.bijective s).2 p
  have he : leafDiffeomorph (t := t) hK s (Q.map s x) = P.map (K.inclusion hK s) x :=
    Subtype.ext (P.restrict_val hK s.property x)
  exact (Q.mean_leaf D s x).symm.trans ((C.label_mean h P hK s x).trans
    ((P.mean_leaf h (K.inclusion hK s) x).trans
      (congrArg (Initial.trace _ (h.spacelike (K.inclusion hK s)).k) he.symm)))

theorem leaf_maximal (s : K)
    (hm : ∀ p : Leaf J t (K.inclusion hK s),
      Initial.trace (h.slab.slice_metric (K.inclusion hK s))
        (h.spacelike (K.inclusion hK s)).k p = 0) :
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) hK
    letI := leafManifold (t := t) hK
    let D := C.temporalSpace h hK
    ∀ p : Leaf K (restricted t K) s, Initial.trace (D.slab.slice_metric s) (D.spacelike s).k p = 0 := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  exact fun p => (C.leaf_trace h P hK s p).trans (hm _)

end TimeCut.Structure
end Curvature
