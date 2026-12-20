import Curvature.Extension.Classical.Interior.Shells.Regularize

/-!
# Separated radial cutoffs on nested shells

Part 8, Lemma 42.11 (`st:classical-extension:annulus-higher`).
The larger cutoff equals one near the shell at three quarters of
the interpolation interval. The smaller cutoff has closed support
in the interior of the halfway shell. Their common smoothing width
is one thirty-second of the radial gap.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior.Shell

variable (H : Shell) {s t u q b : ℝ} {x y : X}

theorem stage_closed (s : ℝ) : IsClosed (H.stage s) := isClosed_Icc.preimage continuous_norm

theorem stage_move (hx : x ∈ H.stage t) (h : ‖x-y‖ ≤ (s-t)*H.gap) : y ∈ H.stage s := by
  have ha := norm_sub_norm_le x y
  have hb := norm_sub_norm_le y x
  rw [norm_sub_rev] at hb
  obtain ⟨hl, hr⟩ := hx
  exact ⟨by linarith, by linarith⟩

theorem stage_interior (hts : t < s) : H.stage t ⊆ interior (H.stage s) := by
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [closedBall_mem_nhds x (mul_pos (sub_pos.mpr hts) H.gap_pos)] with y hy
  exact H.stage_move hx (by rwa [mem_closedBall, dist_comm, dist_eq_norm] at hy)

theorem subset_interior_larger : H.carrier ⊆ interior H.larger.carrier := by
  simpa only [H.stage_zero, H.stage_one] using H.stage_interior zero_lt_one

private theorem cutoff_support (hb : 0 < b) (h : b ≤ (s-q)*H.gap) :
    tsupport (H.cutoffAt q b) ⊆ H.stage s := by
  refine closure_minimal (Function.support_subset_iff'.mpr ?_) (H.stage_closed s)
  intro x hx
  apply H.cutoffAt_const q hb
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  exact indicator_of_notMem (fun hm ↦ hx (H.stage_move hm (hy.trans h))) _

private theorem cutoff_one (hb : 0 < b) (h : b < (q-t)*H.gap) :
    ∀ᶠ x in 𝓝ˢ (H.stage t), H.cutoffAt q b x = 1 := by
  rw [eventually_nhdsSet_iff_forall]
  intro x hx
  filter_upwards [ball_mem_nhds x (sub_pos.mpr h)] with y hy
  apply H.cutoffAt_const q hb
  intro z hz
  have he : ‖x-z‖ ≤ (q-t)*H.gap := by
    rw [← dist_eq_norm, dist_comm]
    exact (dist_triangle z y x).trans (by linarith [mem_ball.mp hy, mem_closedBall.mp hz])
  exact indicator_of_mem (H.stage_move hx he) _

/-- Smoothing radius as a function of interpolation parameters. -/
def smoothing (t s : ℝ) := H.gap / 32 * (s-t)

theorem smoothing_pos (hts : t < s) : 0 < H.smoothing t s :=
  mul_pos (div_pos H.gap_pos (by norm_num)) (sub_pos.mpr hts)

def lowCut (t s : ℝ) := H.cutoffAt (t + 7*(s-t)/8) (H.smoothing t s)

def highCut (t s : ℝ) := H.cutoffAt (t + (s-t)/4) (H.smoothing t s)

theorem lowCut_smooth (t s : ℝ) : ContDiff ℝ ∞ (H.lowCut t s) := H.cutoffAt_smooth _ _

theorem highCut_smooth (t s : ℝ) : ContDiff ℝ ∞ (H.highCut t s) := H.cutoffAt_smooth _ _

theorem lowCut_range (t s : ℝ) (x : X) : H.lowCut t s x ∈ Icc (0:ℝ) 1 :=
  H.cutoffAt_range _ _ x

theorem highCut_range (t s : ℝ) (x : X) : H.highCut t s x ∈ Icc (0:ℝ) 1 :=
  H.cutoffAt_range _ _ x

theorem lowCut_support_strict (hts : t < s) : tsupport (H.lowCut t s) ⊆ interior (H.stage s) := by
  refine subset_trans ?_ (H.stage_interior (show t + 15*(s-t)/16 < s by linarith))
  apply H.cutoff_support (H.smoothing_pos hts)
  unfold smoothing
  nlinarith [mul_pos (sub_pos.mpr hts) H.gap_pos]

theorem highCut_support_strict (hts : t < s) :
    tsupport (H.highCut t s) ⊆ interior (H.stage (t+(s-t)/2)) := by
  refine subset_trans ?_ (H.stage_interior (show t + 3*(s-t)/8 < t+(s-t)/2 by linarith))
  apply H.cutoff_support (H.smoothing_pos hts)
  unfold smoothing
  nlinarith [mul_pos (sub_pos.mpr hts) H.gap_pos]

theorem lowCut_one_larger (hts : t < s) :
    ∀ᶠ x in 𝓝ˢ (H.stage (t+3*(s-t)/4)), H.lowCut t s x = 1 := by
  apply H.cutoff_one (H.smoothing_pos hts)
  unfold smoothing
  nlinarith [mul_pos (sub_pos.mpr hts) H.gap_pos]

theorem lowCut_support (_ht : 0 ≤ t) (_hs : s ≤ 1) (hts : t < s) :
    tsupport (H.lowCut t s) ⊆ H.stage s :=
  (H.lowCut_support_strict hts).trans interior_subset

theorem highCut_support (_ht : 0 ≤ t) (_hs : s ≤ 1) (hts : t < s) :
    tsupport (H.highCut t s) ⊆ H.stage s :=
  (H.highCut_support_strict hts).trans (interior_subset.trans (H.stage_mono (by linarith)))

theorem lowCut_one (_ht : 0 ≤ t) (_hs : s ≤ 1) (hts : t < s) :
    ∀ᶠ x in 𝓝ˢ (H.stage t), H.lowCut t s x = 1 :=
  (H.lowCut_one_larger hts).filter_mono (nhdsSet_mono (H.stage_mono (by linarith)))

theorem highCut_one (_ht : 0 ≤ t) (_hs : s ≤ 1) (hts : t < s) :
    ∀ᶠ x in 𝓝ˢ (H.stage t), H.highCut t s x = 1 := by
  apply H.cutoff_one (H.smoothing_pos hts)
  unfold smoothing
  nlinarith [mul_pos (sub_pos.mpr hts) H.gap_pos]

theorem lowCut_compact (ht : 0 ≤ t) (hs : s ≤ 1) (hts : t < s) :
    HasCompactSupport (H.lowCut t s) :=
  (H.stage_compact ⟨ht.trans hts.le, hs⟩).of_isClosed_subset (isClosed_tsupport _)
    (H.lowCut_support ht hs hts)

theorem highCut_compact (ht : 0 ≤ t) (hs : s ≤ 1) (hts : t < s) :
    HasCompactSupport (H.highCut t s) :=
  (H.stage_compact ⟨ht.trans hts.le, hs⟩).of_isClosed_subset (isClosed_tsupport _)
    (H.highCut_support ht hs hts)

theorem separation : ∃ c : ℝ, 0 < c ∧ ∀ t s : ℝ, 0 ≤ t → s ≤ 1 → t < s →
    ∀ x ∈ tsupport (H.highCut t s), ∀ y, H.lowCut t s y ≠ 1 → c*(s-t) ≤ ‖x-y‖ := by
  refine ⟨H.gap/4, div_pos H.gap_pos (by norm_num), ?_⟩
  intro t s _ _ hts x hx y hy
  apply le_of_not_gt
  intro hd
  have h₁ := interior_subset (H.highCut_support_strict hts hx)
  have h₂ : y ∈ H.stage (t + 3*(s-t)/4) := H.stage_move h₁ (by linarith)
  exact hy ((eventually_nhdsSet_iff_forall.mp (H.lowCut_one_larger hts) y h₂).self_of_nhds)

private theorem cut_bound (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t s : ℝ, t < s →
    ∀ q x, ‖iteratedFDeriv ℝ m (H.cutoffAt q (H.smoothing t s)) x‖ ≤ C * ((s-t)^m)⁻¹ := by
  obtain ⟨C, hC, h⟩ := H.cutoffAt_bound m
  have hg := H.gap_pos
  refine ⟨C * ((H.gap / 32)^m)⁻¹, by positivity, ?_⟩
  intro t s hts q x
  refine (h q _ (H.smoothing_pos hts) x).trans_eq ?_
  rw [smoothing, mul_pow, mul_inv, mul_assoc]

theorem lowCut_bound (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t s : ℝ, 0 ≤ t → s ≤ 1 → t < s →
    ∀ x, ‖iteratedFDeriv ℝ m (H.lowCut t s) x‖ ≤ C * ((s-t)^m)⁻¹ := by
  obtain ⟨C, hC, h⟩ := H.cut_bound m
  exact ⟨C, hC, fun t s _ _ hts ↦ h t s hts _⟩

theorem highCut_bound (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t s : ℝ, 0 ≤ t → s ≤ 1 → t < s →
    ∀ x, ‖iteratedFDeriv ℝ m (H.highCut t s) x‖ ≤ C * ((s-t)^m)⁻¹ := by
  obtain ⟨C, hC, h⟩ := H.cut_bound m
  exact ⟨C, hC, fun t s _ _ hts ↦ h t s hts _⟩

end Curvature.Extension.Classical.Interior.Shell
