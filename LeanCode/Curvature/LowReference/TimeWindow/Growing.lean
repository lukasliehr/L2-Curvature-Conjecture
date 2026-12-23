import Curvature.LowReference.TimeWindow.BulkTerms

/-!
# Finite, continuous and nondecreasing quantities

For `st:low-reference:time-window:bootstrap`. The tested quantities of a time window are finite,
continuous and nondecreasing on the closed interval. This holds for the running norm of a continuous
function and for a quantity whose square has increments between zero and `L (s - q)`, in particular
for the integrated terms, and it is preserved by sums. For such a quantity the supremum over `[0,s]`
is the value at `s`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

/-- The quantity `Z` is finite, continuous and nondecreasing on `[0,T]`. -/
structure Growing (T : ℝ) (Z : ℝ → ℝ≥0∞) : Prop where
  finite : ∀ s ∈ Icc 0 T, Z s < ⊤
  continuous : ContinuousOn Z (Icc 0 T)
  mono : MonotoneOn Z (Icc 0 T)

variable {T : ℝ} {Z Z' : ℝ → ℝ≥0∞}

namespace Growing

theorem congr (h : Growing T Z) (he : ∀ s ∈ Icc 0 T, Z' s = Z s) : Growing T Z' where
  finite s hs := (he s hs).trans_lt (h.finite s hs)
  continuous := h.continuous.congr he
  mono q hq s hs hqs := by
    rw [he q hq,he s hs]
    exact h.mono hq hs hqs

theorem add (h : Growing T Z) (h' : Growing T Z') : Growing T fun s => Z s + Z' s where
  finite s hs := ENNReal.add_lt_top.mpr ⟨h.finite s hs,h'.finite s hs⟩
  continuous := h.continuous.add h'.continuous
  mono _ hq _ hs hqs := add_le_add (h.mono hq hs hqs) (h'.mono hq hs hqs)

/-- The real values are continuous. -/
theorem real (h : Growing T Z) : ContinuousOn (fun s => (Z s).toReal) (Icc 0 T) :=
  ENNReal.continuousOn_toReal.comp h.continuous fun s hs => (h.finite s hs).ne

/-- A finite nondecreasing quantity with continuous real values. -/
theorem of_real (hf : ∀ s ∈ Icc 0 T, Z s < ⊤)
    (hc : ContinuousOn (fun s => (Z s).toReal) (Icc 0 T)) (hm : MonotoneOn Z (Icc 0 T)) :
    Growing T Z where
  finite := hf
  continuous := (ENNReal.continuous_ofReal.comp_continuousOn hc).congr fun s hs =>
    (ENNReal.ofReal_toReal (hf s hs).ne).symm
  mono := hm

/-- A finite quantity whose square has increments between zero and `L (s - q)`. -/
theorem of_square {L : ℝ} (hf : ∀ s ∈ Icc 0 T, Z s < ⊤)
    (hL : ∀ q s : ℝ, 0 ≤ q → q ≤ s → s ≤ T → 0 ≤ (Z s).toReal ^ 2 - (Z q).toReal ^ 2 ∧
      (Z s).toReal ^ 2 - (Z q).toReal ^ 2 ≤ L * (s - q)) : Growing T Z := by
  have hc : ContinuousOn (fun s => (Z s).toReal ^ 2) (Icc 0 T) := by
    have hl : LipschitzOnWith L.toNNReal (fun s => (Z s).toReal ^ 2) (Icc 0 T) := by
      refine LipschitzOnWith.of_dist_le_mul fun q hq s hs => ?_
      have key {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
          |(Z b).toReal ^ 2 - (Z a).toReal ^ 2| ≤ L.toNNReal * |b - a| := by
        have h := hL a b ha.1 hab hb.2
        rw [abs_of_nonneg h.1,abs_of_nonneg (sub_nonneg.mpr hab)]
        exact h.2.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (sub_nonneg.mpr hab))
      rw [Real.dist_eq,Real.dist_eq]
      rcases le_total q s with h | h
      · rw [abs_sub_comm,abs_sub_comm q]
        exact key hq hs h
      · exact key hs hq h
    exact hl.continuousOn
  refine of_real hf (hc.sqrt.congr fun s _ => (Real.sqrt_sq ENNReal.toReal_nonneg).symm)
    fun q hq s hs hqs => ?_
  refine (ENNReal.toReal_le_toReal (hf q hq).ne (hf s hs).ne).mp ?_
  exact (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp
    (sub_nonneg.mp (hL q s hq.1 hqs hs.2).1)

/-- The running norm of a bounded continuous function. -/
theorem running {v : ℝ → ℝ≥0∞} (hv : ContinuousOn v (Icc 0 T))
    (hb : ∃ K : ℝ≥0, ∀ u ∈ Icc 0 T, v u ≤ K) : Growing T (runningNorm v) := by
  obtain ⟨K,hK⟩ := hb
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : runningNorm v s = ⨆ t ∈ Icc 0 s, v t :=
    runningNorm_eq hs.1 (hv.mono (Icc_subset_Icc_right hs.2))
  refine ⟨fun s hs => ?_,runningNorm_continuous hv,fun q hq s hs hqs => ?_⟩
  · rw [he s hs]
    exact (iSup₂_le fun t ht => hK t ⟨ht.1,ht.2.trans hs.2⟩).trans_lt ENNReal.coe_lt_top
  · rw [he q hq,he s hs]
    exact biSup_mono fun t ht => ⟨ht.1,ht.2.trans hqs⟩

/-- The supremum over `[0,s]` is the value at `s`. -/
theorem iSup_eq (h : Growing T Z) {s : ℝ} (hs : s ∈ Icc 0 T) : ⨆ r ∈ Icc 0 s, Z r = Z s :=
  le_antisymm (iSup₂_le fun _ hr => h.mono ⟨hr.1,hr.2.trans hs.2⟩ hs hr.2)
    (le_iSup₂_of_le s ⟨hs.1,le_rfl⟩ le_rfl)

/-- The supremum over `[0,s]` has the same properties. -/
theorem sup (h : Growing T Z) : Growing T fun s => ⨆ r ∈ Icc 0 s, Z r :=
  h.congr fun _ hs => h.iSup_eq hs

end Growing

/-- The integrated terms are finite, continuous and nondecreasing. -/
theorem BulkTerm.growing (h : BulkTerm T Z) : Growing T Z := by
  obtain ⟨f,hm,⟨K,hK⟩,hZ⟩ := h
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_const (c := K)).mono_fun hm.aestronglyMeasurable (.of_forall fun t => by
      change ‖f t‖ ≤ ‖K‖
      rw [Real.norm_of_nonneg (hK t).1]
      exact (hK t).2.trans (le_abs_self K))
  refine .of_square (L := K) (fun s hs => (hZ s hs).1) fun q s hq hqs hs => ?_
  have he : (Z s).toReal ^ 2 - (Z q).toReal ^ 2 = ∫ t in q..s, f t := by
    rw [(hZ s ⟨hq.trans hqs,hs⟩).2,(hZ q ⟨hq,hqs.trans hs⟩).2]
    exact intervalIntegral.integral_interval_sub_left (hi 0 s) (hi 0 q)
  rw [he]
  refine ⟨intervalIntegral.integral_nonneg hqs fun t _ => (hK t).1,?_⟩
  refine (intervalIntegral.integral_mono_on hqs (hi q s) intervalIntegrable_const
    fun t _ => (hK t).2).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

end Curvature.LowReference.TimeWindow
