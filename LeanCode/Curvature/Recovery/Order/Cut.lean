import Curvature.Cartan.Slab
import Curvature.Measure.Coarea.SlabDivergence.Flat
import Curvature.Recovery.Setting.Norms

/-!
# Closed cuts and the leaves of a reference slab

For Definition `st:universal-order:setting`. The quantities of a low slab are taken over a nonempty
closed interval `[a,b]` of its times, which can be a single time. A reference slab is a framed slab
with its full levels as leaves, so its norms are those of the recovery setting. Over a cut the slice
norms are Borel functions of time, and all time integrals over a single time are zero.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Harmonic (X)
open Temporal (Leaf inclusion)

/-! ### Closed cuts -/

/-- A nonempty closed interval `[left,right]` in a time interval. -/
structure ClosedCut (J : Time.Interval) where
  left : ℝ
  right : ℝ
  le : left ≤ right
  subset : Icc left right ⊆ J.carrier

namespace ClosedCut

variable {J : Time.Interval} (K : ClosedCut J)

/-- The cut as a time interval. -/
abbrev interval : Time.Interval := ⟨Icc K.left K.right,ordConnected_Icc⟩

/-- The left cap of the cut. -/
def start : J := ⟨K.left,K.subset (left_mem_Icc.mpr K.le)⟩

/-- The cut at a single time. -/
def point (s : J) : ClosedCut J := ⟨s.val,s.val,le_rfl,fun _ hr => by
  rw [Icc_self,mem_singleton_iff] at hr
  exact hr ▸ s.property⟩

/-- The whole of a closed interval. -/
def whole {a b : ℝ} (hab : a ≤ b) (h : J.carrier = Icc a b) : ClosedCut J := ⟨a,b,hab,h.ge⟩

/-- A cut has positive length exactly when its ends differ. -/
theorem long_iff : Long K.interval ↔ K.left < K.right :=
  ⟨fun ⟨_,ha,_,hb,h⟩ => ha.1.trans_lt (h.trans_le hb.2),
    fun h => ⟨_,left_mem_Icc.mpr h.le,_,right_mem_Icc.mpr h.le,h⟩⟩

theorem point_not_long (s : J) : ¬Long (point s).interval := fun h =>
  lt_irrefl _ ((long_iff _).mp h)

end ClosedCut

/-! ### Reference slabs as framed slabs -/

section Reference

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {C : Setting I g t} {J : Time.Domain}
  {a : J} {b : ℝ} [∀ s : J, ChartedSpace X (Leaf J t s)]
  [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] {Φ : ℝ × Leaf J t a → M}
  (h : Cartan.ReferenceSlab C J a b Φ)

include h

/-- Every level of a nonempty reference slab is occupied. -/
theorem _root_.Curvature.Cartan.ReferenceSlab.occupied [Nonempty M] (s : J) :
    Nonempty (Leaf J t s) := by
  obtain ⟨⟨_,x⟩,-⟩ := h.product.onto (Classical.arbitrary M)
  exact ⟨⟨Φ (s.val,x),h.product.level s.val s.property x⟩⟩

theorem _root_.Curvature.Cartan.ReferenceSlab.range_clock [Nonempty M] : range t = J.carrier := by
  refine subset_antisymm (range_subset_iff.mpr h.product.values) fun s hs => ?_
  obtain ⟨p⟩ := h.occupied ⟨s,hs⟩
  exact ⟨p.val,p.property⟩

/-- A reference slab with its levels is a temporal space, with flattening charts at the caps. -/
theorem _root_.Curvature.Cartan.ReferenceSlab.space [Nonempty M] : Temporal.Space I g J t where
  slab := h.slab
  onto := h.range_clock
  atlas := C.atlas
  flatten s p := by
    obtain ⟨c,χ,hχ,-,hs,he⟩ := h.slab.flatten C.atlas s p
    exact ⟨c,χ,hχ,hs,he⟩

/-- A reference slab is a framed slab whose leaves are the levels of the clock. -/
theorem _root_.Curvature.Cartan.ReferenceSlab.framed [Nonempty M] :
    FramedSlab C J.toInterval (Leaf J t) (inclusion J t) where
  vacuum := h.vacuum
  coulomb := h.coulomb
  nonempty := ⟨a.val,a.property⟩
  length := by
    rw [h.interval,Real.volume_Icc]
    exact ENNReal.ofReal_le_one.mpr h.width
  level := h.level
  occupied := h.occupied
  complete := h.complete
  image _ := h.range_clock
  charts _ p := h.space.clockChart h.product.clock p

end Reference

/-! ### Slice norms over a cut -/

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)]
  [∀ s, SecondCountableTopology (P s)] {j : ∀ s, P s → M} (h : FramedSlab C J P j)
  {κ : Type*} [Fintype κ]

/-- The leaves of a framed slab over a closed cut. -/
abbrev FramedSlab.over (K : ClosedCut J) :
    Leaves K.interval (fun s => P (K.interval.inclusion K.subset s)) M := h.leaves.cut K.subset

/-- The slice norms of a smooth array are Borel functions of time on every cut, for every
exponent in `[0,∞]`. -/
theorem FramedSlab.measurable_over [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (K : ClosedCut J) {U : M → κ → ℝ} (hU : SmoothArray I U) (p : ℝ≥0∞) :
    Measurable ((h.over K).slice p U) := (h.borel.cut K.subset).slice hU.measurable p

/-- Every time integral over a single time is zero. -/
theorem FramedSlab.over_point (s : J) (q p : ℝ≥0∞) (U : M → κ → ℝ) :
    (h.over (.point s)).mixed q p U = 0 ∧ (h.over (.point s)).bulk U = 0 :=
  (h.over _).single_time (ClosedCut.point_not_long s) q p U

end Slab

end Curvature.Recovery
