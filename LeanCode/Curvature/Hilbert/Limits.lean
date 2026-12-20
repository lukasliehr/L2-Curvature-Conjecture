import Curvature.Fourier.Background.Dominated
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp

/-!
# Segment estimates, dominated limits and contractions

The estimates include a degenerate segment and a zero contraction
coefficient. The fixed point argument takes place on the closed subtype.
-/

open Filter MeasureTheory Function Set Topology
open scoped NNReal

namespace Curvature.Hilbert

/-- Lemma 10.45 (`st:fd010-1:segment-increments`). Only the interior
derivatives enter, and the two total representatives need no regularity
off the segment. -/
theorem segment_increments {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {a b : ℝ} (hab : a ≤ b) {f h : ℝ → V}
    (hf : ContinuousOn f (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (h t) t) :
    f b - f a = (∫ t in a..b, h t) ∧
    f a - f b = (∫ t in b..a, h t) ∧
    ∀ B : ℝ, (∀ t ∈ Icc a b, ‖h t‖ ≤ B) → ‖f b - f a‖ ≤ (b - a) * B := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf hd
    (hh.intervalIntegrable_of_Icc (μ := volume) hab)
  refine ⟨he.symm, by rw [intervalIntegral.integral_symm, he, neg_sub], fun B hB => ?_⟩
  rw [← he, mul_comm, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (f := h) (by rw [uIoc_of_le hab]; exact fun x hx => hB x (Ioc_subset_Icc_self hx))

/-- Lemma 6.5 (`st:fm006-1:dominated-convergence`), with integrability
of the pointwise limit and every approximant. -/
theorem dominated_convergence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {u g : X → ℝ} (hf : ∀ n, Measurable (f n)) (hg : Integrable g μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hb : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ g x) :
    (∀ n, Integrable (f n) μ) ∧ Integrable u μ ∧
      Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
  have hm := fun n => (hf n).aestronglyMeasurable (μ := μ)
  obtain ⟨hi, hu, _⟩ := Fourier.dominated_integration hm ht hg hb
  exact ⟨hi, hu, tendsto_integral_of_dominated_convergence g hm hg hb ht⟩

private theorem finite_iterate_bound {Y : Type*} [MetricSpace Y] {T : Y → Y}
    {q : ℝ≥0} (ht : ContractingWith q T) (x : Y) (n : ℕ) :
    dist (T^[n] x) x ≤ dist x (T x) / (1 - (q : ℝ)) := by
  have hq := ht.one_sub_K_pos
  induction n with
  | zero => simp [div_nonneg dist_nonneg hq.le]
  | succ n ih =>
    rw [iterate_succ_apply']
    calc
      _ ≤ dist (T (T^[n] x)) (T x) + dist x (T x) := by
        rw [dist_comm x]; exact dist_triangle _ _ _
      _ ≤ q * (dist x (T x) / (1 - (q : ℝ))) + dist x (T x) := by
        exact add_le_add ((ht.dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left ih q.coe_nonneg)) le_rfl
      _ = _ := by field_simp; ring

/-- Lemma 6.14 (`st:hilbert-a:contraction`). Distances are those of
the Banach space restricted to the domain. The same point and constant
work for all choices of the starting value and all finite truncations. -/
theorem contraction {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {C : Set Y} (hc : IsClosed C) (hne : C.Nonempty) {q : ℝ≥0} (hq : q < 1)
    {T : C → C} (hl : LipschitzWith q T) :
    ∃ x : C, T x = x ∧ (∀ y : C, T y = y → y = x) ∧
      ∀ (u : C) (j : ℕ), dist (T^[j + 1] u) (T^[j] u) ≤ (q : ℝ) ^ j * dist (T u) u ∧
        (∀ m : ℕ, j < m → dist (T^[m] u) (T^[j] u) ≤
          (q : ℝ) ^ j / (1 - q) * dist (T u) u) ∧
        dist x (T^[j] u) ≤ (q : ℝ) ^ j / (1 - q) * dist (T u) u := by
  letI := hc.completeSpace_coe
  letI := hne.to_subtype
  have h : ContractingWith q T := ⟨hq, hl⟩
  refine ⟨h.fixedPoint T, h.fixedPoint_isFixedPt, fun _ => h.fixedPoint_unique,
    fun u j => ⟨?_, ?_, ?_⟩⟩
  · rw [dist_comm, mul_comm, dist_comm (T u)]
    exact hl.dist_iterate_succ_le_geometric u j
  · intro m hm
    have H := finite_iterate_bound h (T^[j] u) (m - j)
    rw [← iterate_add_apply, Nat.sub_add_cancel hm.le, ← iterate_succ_apply' T j u] at H
    exact H.trans ((div_le_div_of_nonneg_right (hl.dist_iterate_succ_le_geometric u j)
      h.one_sub_K_pos.le).trans_eq (by rw [dist_comm u]; ring))
  · rw [dist_comm]
    exact (h.apriori_dist_iterate_fixedPoint_le u j).trans_eq (by rw [dist_comm u]; ring)

end Curvature.Hilbert
