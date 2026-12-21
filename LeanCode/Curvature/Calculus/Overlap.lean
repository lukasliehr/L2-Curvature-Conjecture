import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.Set.Card

/-!
# Countable covers and bounded overlap

Lemma `st:fd188-2:overlap`. The two bounds are independent. In
particular, the multiplicity estimate also holds for a family that
does not cover, and for an empty family or a zero multiplicity.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature

variable {Y ι : Type*} [MeasurableSpace Y] {μ : Measure Y} {V : ι → Set Y}
    {g : Y → ℝ≥0∞} {N : ℕ}

omit [MeasurableSpace Y] in
theorem tsum_indicator_le (h : ∀ y (J : Finset ι), (∀ i ∈ J, y ∈ V i) → J.card ≤ N)
    (g : Y → ℝ≥0∞) (y : Y) :
    ∑' i, (V i).indicator g y ≤ N * g y := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun J => ?_
  have he : ∑ i ∈ J, (V i).indicator g y =
      ∑ _i ∈ J.filter (fun i => y ∈ V i), g y := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by simp only [Set.indicator]
  rw [he,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr (h y _ fun _ hi => (Finset.mem_filter.mp hi).2)) _

variable [Countable ι]

theorem lintegral_sum_indicator (μ : Measure Y) (hg : Measurable g)
    (hV : ∀ i, MeasurableSet (V i)) :
    (∫⁻ y, ∑' i, (V i).indicator g y ∂μ) = ∑' i, ∫⁻ y in V i, g y ∂μ := by
  rw [lintegral_tsum (fun i => (hg.indicator (hV i)).aemeasurable)]
  exact tsum_congr fun i => lintegral_indicator (hV i) g

theorem lintegral_cover (μ : Measure Y) (hg : Measurable g)
    (hV : ∀ i, MeasurableSet (V i)) (h : ∀ y, ∃ i, y ∈ V i) :
    (∫⁻ y, g y ∂μ) ≤ ∑' i, ∫⁻ y in V i, g y ∂μ := by
  rw [← lintegral_sum_indicator μ hg hV]
  apply lintegral_mono
  intro y
  obtain ⟨i,hi⟩ := h y
  exact (indicator_of_mem hi g).symm.le.trans (ENNReal.le_tsum (f := fun j => (V j).indicator g y) i)

theorem lintegral_overlap (μ : Measure Y) (hg : Measurable g)
    (hV : ∀ i, MeasurableSet (V i))
    (h : ∀ y (J : Finset ι), (∀ i ∈ J, y ∈ V i) → J.card ≤ N) :
    (∑' i, ∫⁻ y in V i, g y ∂μ) ≤ N * ∫⁻ y, g y ∂μ := by
  rw [← lintegral_sum_indicator μ hg hV,← lintegral_const_mul _ hg]
  exact lintegral_mono (tsum_indicator_le h g)

theorem lintegral_overlap_ncard (μ : Measure Y) (hg : Measurable g)
    (hV : ∀ i, MeasurableSet (V i))
    (h : ∀ y, {i | y ∈ V i}.Finite ∧ {i | y ∈ V i}.ncard ≤ N) :
    (∑' i, ∫⁻ y in V i, g y ∂μ) ≤ N * ∫⁻ y, g y ∂μ := by
  refine lintegral_overlap μ hg hV fun y J hJ => ?_
  have hs : (J : Set ι) ⊆ {i | y ∈ V i} := fun i hi => hJ i hi
  rw [← ncard_coe_finset]
  exact (ncard_le_ncard hs (h y).1).trans (h y).2

theorem lintegral_overlap_real {B : ℝ} (μ : Measure Y) (hg : Measurable g)
    (hV : ∀ i, MeasurableSet (V i))
    (h : ∀ y (J : Finset ι), (∀ i ∈ J, y ∈ V i) → (J.card : ℝ) ≤ B) :
    (∑' i, ∫⁻ y in V i, g y ∂μ) ≤ ENNReal.ofReal B * ∫⁻ y, g y ∂μ := by
  refine (lintegral_overlap (N := ⌊B⌋₊) μ hg hV
    (fun y J hJ => Nat.le_floor (h y J hJ))).trans (mul_le_mul_left ?_ _)
  rcases le_total 0 B with hb|hb
  · rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le hb)
  rw [Nat.floor_of_nonpos hb,Nat.cast_zero]
  exact zero_le

end Curvature
