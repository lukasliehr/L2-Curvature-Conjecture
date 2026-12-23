import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.OrderClosed

/-!
# Countable unions of points and intervals

The label spaces of Definition `st:fm178-1:signed-data`. A label is a point or a point of one of
countably many subintervals of a time set. The points carry counting measure and the intervals
Lebesgue measure. A property holds almost everywhere exactly when it holds at every point label
and almost everywhere on each interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Recovery

/-- The index data of a countable disjoint union of points and subintervals of `J`. -/
structure Labels (J : Set ℝ) where
  Point : Type
  Piece : Type
  countablePoint : Countable Point
  countablePiece : Countable Piece
  interval : Piece → Set ℝ
  connected : ∀ i, (interval i).OrdConnected
  subset : ∀ i, interval i ⊆ J

namespace Labels

variable {J : Set ℝ} (L : Labels J)

instance : Countable L.Point := L.countablePoint
instance : Countable L.Piece := L.countablePiece
instance : MeasurableSpace L.Point := ⊤
instance : DiscreteMeasurableSpace L.Point := ⟨fun _ => trivial⟩

/-- The disjoint union, with the Borel structure on each interval. -/
abbrev Γ : Type := L.Point ⊕ Σ i, L.interval i

/-- The label of a time in an interval. -/
def tagged (i : L.Piece) (x : L.interval i) : L.Γ := .inr ⟨i,x⟩

/-- Lebesgue measure on an interval, as a subtype. -/
abbrev length (i : L.Piece) : Measure (L.interval i) := volume.comap Subtype.val

/-- Counting measure on the points and Lebesgue measure on the intervals. -/
def ν : Measure L.Γ :=
  (Measure.count : Measure L.Point).map .inl + .sum fun i => (L.length i).map (L.tagged i)

private theorem sigma_iff {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {A : Set (Σ i, β i)} : MeasurableSet A ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' A) :=
  MeasurableSpace.measurableSet_iInf

theorem measurable_tagged (i : L.Piece) : Measurable (L.tagged i) :=
  measurable_inr.comp fun _ h => sigma_iff.mp h i

/-- A map on the labels is measurable once it is measurable on each interval. -/
theorem measurable_iff {β : Type*} [MeasurableSpace β] {f : L.Γ → β} :
    Measurable f ↔ ∀ i, Measurable fun x => f (L.tagged i x) := by
  refine ⟨fun h i => h.comp (L.measurable_tagged i),fun h => ?_⟩
  refine measurable_fun_sum (measurable_from_top) fun s hs => ?_
  exact sigma_iff.mpr fun i => h i hs

theorem measurable_interval (i : L.Piece) : MeasurableSet (L.interval i) :=
  (L.connected i).measurableSet

theorem tagged_embedding (i : L.Piece) : MeasurableEmbedding (L.tagged i) where
  injective x y h := by
    have := Sum.inr_injective h
    simpa using this
  measurable := L.measurable_tagged i
  measurableSet_image' {A} hA := by
    refine measurableSet_sum_iff.mpr ⟨trivial,?_⟩
    · refine sigma_iff.mpr fun k => ?_
      by_cases h : k = i
      · subst h
        convert hA
        ext x
        simp [tagged]
      · convert MeasurableSet.empty
        ext x
        simp only [tagged,mem_preimage,mem_image,Sum.inr.injEq,mem_empty_iff_false,iff_false]
        rintro ⟨y,-,hy⟩
        exact h (congrArg Sigma.fst hy).symm

instance (i : L.Piece) : SigmaFinite (L.length i) := by
  refine SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable ?_
  rw [(MeasurableEmbedding.subtype_coe (L.measurable_interval i)).map_comap,Subtype.range_coe]
  infer_instance

instance : SFinite L.ν := by unfold ν; infer_instance

/-- Integration over the labels. -/
theorem lintegral_eq {f : L.Γ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ γ, f γ ∂L.ν =
    ∑' i, f (.inl i) + ∑' i, ∫⁻ x, f (L.tagged i x) ∂L.length i := by
  rw [ν,lintegral_add_measure,lintegral_sum_measure,lintegral_map hf measurable_inl,
    lintegral_count]
  exact congrArg _ (tsum_congr fun i => lintegral_map hf (L.measurable_tagged i))

/-- Almost every label: every point, and almost every time of each interval. -/
theorem ae_iff {p : L.Γ → Prop} : (∀ᵐ γ ∂L.ν, p γ) ↔
    (∀ i, p (.inl i)) ∧ ∀ i, ∀ᵐ x ∂L.length i, p (L.tagged i x) := by
  have hl : MeasurableEmbedding (Sum.inl : L.Point → L.Γ) :=
    ⟨Sum.inl_injective,measurable_inl,fun _ h => h.inl_image⟩
  rw [ν,ae_add_measure_iff,Measure.ae_sum_iff,hl.ae_map_iff]
  refine and_congr ?_ (forall_congr' fun i => (L.tagged_embedding i).ae_map_iff)
  rw [MeasureTheory.ae_iff,Measure.count_eq_zero_iff,eq_empty_iff_forall_notMem]
  simp

end Labels

end Curvature.Recovery
