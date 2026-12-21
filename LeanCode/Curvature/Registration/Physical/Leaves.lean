import Curvature.Registration.Physical.Clock
import Curvature.Registration.Physical.Smooth

/-!
# Relabelling the full leaves

For an affine time change the level predicates, not merely the
diffeomorphism types of the levels, agree at corresponding times.
Use this equality to reuse the charts and inclusion. The spatial
coordinates of the ambient flattening charts are unchanged.

See `st:registration:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf inclusion)
local notation "S" => 𝓘(ℝ,X)

namespace Change
section Transport

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J K : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    (c : Change J K)


open MaximalSlab (transferCharts transferManifold transferDiffeo transfer_apply)

section Cast

variable {L L' : M → Prop} (e : L = L') [ChartedSpace X (Subtype L')]

private theorem cast_smooth (h : ContMDiff S I ∞ (Subtype.val : Subtype L' → M)) :
    letI := transferCharts e
    ContMDiff S I ∞ (Subtype.val : Subtype L → M) := by
  subst L
  exact h

private theorem cast_immersion
    (h : ∀ p : Subtype L', Function.Injective (mfderiv S I (Subtype.val : Subtype L' → M) p)) :
    letI := transferCharts e
    ∀ p : Subtype L, Function.Injective (mfderiv S I (Subtype.val : Subtype L → M) p) := by
  subst L
  exact h

private def flat {p : M} (hp : t p ∈ J.carrier) (d : Temporal.FlatChart I J t p) :
    Temporal.FlatChart I K (c.clock t) p where
  e := d.e
  mem := d.mem
  open_source := d.open_source
  continuous := d.continuous
  continuous_inv := d.continuous_inv
  W := d.W
  isOpen := d.isOpen
  target := by rw [d.target,clock,c.ends hp]
  center := d.center
  level := by
    intro q hq
    rw [clock,clock,c.e.injective.eq_iff,d.level q hq]
  forward := d.forward
  inverse := d.inverse

private theorem cast_flat (ht : ∀ p, t p ∈ J.carrier)
    (h : ∀ p : Subtype L', ∃ (d : Temporal.FlatChart I J t p.val)
      (χ : OpenPartialHomeomorph (Subtype L') X), χ ∈ maximalAtlas S ∞ (Subtype L') ∧
        χ.source = Subtype.val ⁻¹' d.e.source ∧ ∀ q ∈ χ.source, d.e q.val = (0,χ q)) :
    letI := transferCharts e
    ∀ p : Subtype L, ∃ (d : Temporal.FlatChart I K (c.clock t) p.val)
      (χ : OpenPartialHomeomorph (Subtype L) X), χ ∈ maximalAtlas S ∞ (Subtype L) ∧
        χ.source = Subtype.val ⁻¹' d.e.source ∧ ∀ q ∈ χ.source, d.e q.val = (0,χ q) := by
  subst L
  intro p
  obtain ⟨d,χ,hχ,hs,he⟩ := h p
  exact ⟨c.flat (ht _) d,χ,hχ,hs,he⟩

end Cast

section Leaf

variable [∀ s : J, ChartedSpace X (Leaf J t s)]

@[implicit_reducible] def charts (s : K) : ChartedSpace X (Leaf K (c.clock t) s) :=
  transferCharts (c.predicate t s)

def relabel (s : K) :
    letI := c.charts (t := t) s
    Leaf K (c.clock t) s ≃ₘ^∞⟮S,S⟯ Leaf J t (c.index.symm s) :=
  transferDiffeo (c.predicate t s)

theorem relabel_apply (s : K) (p : Leaf K (c.clock t) s) :
    letI := c.charts (t := t) s
    (c.relabel (t := t) s p).val = p.val := transfer_apply (c.predicate t s) p

variable [∀ s : J, IsManifold S ∞ (Leaf J t s)]

theorem manifold (s : K) :
    letI := c.charts (t := t) s
    IsManifold S ∞ (Leaf K (c.clock t) s) :=
  transferManifold (c.predicate t s)

variable [FiniteDimensional ℝ E]

omit [∀ s : J, IsManifold S ∞ (Leaf J t s)] in
theorem space (h : Temporal.Space I g J t) :
    letI := c.charts (t := t)
    Temporal.Space I g K (c.clock t) := by
  letI := c.charts (t := t)
  have hc := h.slab.clock
  have hr : range (c.clock t) = K.carrier := by
    change range (c.e ∘ t) = _
    rw [Set.range_comp,h.onto,c.image]
  refine ⟨⟨h.slab.dimension,h.slab.spatial,h.slab.metric,c.clock_regular hc,
    fun p => (c.square_eq hc p).trans_lt (h.slab.timelike p),
    fun p => hr ▸ mem_range_self p,?_,?_,fun _ => Topology.IsEmbedding.subtypeVal,
    fun s => cast_smooth (c.predicate t s) (h.slab.smooth (c.index.symm s)),
    fun s => cast_immersion (c.predicate t s) (h.slab.immersion (c.index.symm s))⟩,
    hr,h.atlas,fun s => c.cast_flat (c.predicate t s) h.slab.values
      (h.flatten (c.index.symm s))⟩
  · intro p
    exact (h.slab.interior p).trans (c.interior_iff (t p)).symm
  · intro s
    exact Subtype.range_val

end Leaf
end Transport

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M} {a b : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F a b γ)


variable {K : Time.Domain} (c : Change J K)
include h in
theorem physical {a' b' : ℝ} (hi : K.carrier = Icc a' b') :
    letI := c.charts (t := t)
    letI := c.manifold (t := t)
    Physical I g K (c.clock t) (c.labels F) a' b' γ := by
  letI := c.charts (t := t)
  letI := c.manifold (t := t)
  exact ⟨hi,c.space h.space,c.cauchy h.space.slab.clock h.cauchy,
    c.param h.space.slab.clock h.param,h.labelMetric,h.complete⟩

end Change
end Curvature.Registration
