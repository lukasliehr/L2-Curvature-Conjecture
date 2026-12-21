import Curvature.Geometry.TimeCut.Parametrization.Paths
import Curvature.Geometry.TimeCut.Metric
import Curvature.Introduction.CauchyRestriction

/-!
# Cauchy levels for the actual time cut

Lemma 134.9 (`st:finite-P1:cauchy-restriction`). The normal paths come
from the given parametrization and every inclusion property is supplied
by the cut atlas and its induced metric.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut.Structure
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J K : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold 𝓘(ℝ, X) ∞ N]
    [∀ s : J, ChartedSpace X (Temporal.Leaf J t s)]

local notation "R" => (𝓡∂ 4)

theorem cauchy (C : Structure I t K) (h : Temporal.Space I g J t)
    (P : Temporal.Parametrization I g J t F) (hK : K.carrier ⊆ J.carrier)
    (hall : ∀ s ∈ J.carrier, Causal.Cauchy I g (Curvature.normal I g t) (I.boundary M) t s)
    {s : ℝ} (hs : s ∈ K.carrier) :
    letI := C.charts
    Causal.Cauchy R (C.metric g) (Curvature.normal R (C.metric g) (t ∘ Subtype.val))
      ((R).boundary (Cut t K)) (t ∘ Subtype.val) s := by
  letI := C.charts
  exact Causal.cauchy_restriction h.slab.metric.toSmoothMetric h.slab.clock h.slab.timelike
    h.slab.values (fun p hp => (h.boundary p).mpr hp) hall P.normal_line hK
    Topology.IsEmbedding.subtypeVal (by ext; simp) (fun q hq => (C.boundary q).mp hq)
    (C.smooth.of_le (by simp)) (C.metric_apply g) (C.normal h.slab.metric h.slab.clock) hs

end Curvature.TimeCut.Structure
