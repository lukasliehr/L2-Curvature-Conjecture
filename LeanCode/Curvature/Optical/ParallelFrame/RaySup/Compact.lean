import Curvature.Optical.ParallelFrame.RaySup.Cube

/-!
# The fourth power estimate with compact spatial support

For `st:fm096-1:ray-sup` a scalar test supported in a fixed
spatial compact set has finite maximal norm. Combine the ray
increment for the fourth power with the planar cube estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Optical.RaySup

open Sharp (X time slab xt)

variable {s : ℝ} {f a g : Field} {K : Set X}

theorem finite_maximum (hs : 0 < s) (hf : ContinuousOn f (strip s))
    (hk : IsCompact K) (hoff : ∀ t ∈ Icc 0 s, ∀ x ∉ K, f (t,x) = 0) :
    xt s 4 ⊤ f < ⊤ := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn
    (hf.mono (prod_mono Subset.rfl (subset_univ _)))
  have hb : MemLp (K.indicator fun _ => B) 4 volume :=
    memLp_indicator_const 4 hk.measurableSet B (Or.inr hk.measure_lt_top.ne)
  rw [xt_eq hs hf]
  refine lt_of_le_of_lt (eLpNorm_mono_enorm ?_) hb.2
  intro x
  rw [enorm_eq_self]
  refine iSup₂_le fun t ht => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,← ofReal_norm,← ofReal_norm,Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal ((hB (t,x) ⟨ht,hx⟩).trans (le_abs_self _))
  simp [hoff t ht x hx]

theorem fourth_time (hs : 0 < s) (hf : ContDiffOn ℝ 1 f (strip s))
    (hn : ∀ z ∈ strip s, 0 ≤ f z)
    (hg : ContinuousOn g (strip s)) (hb : ∀ z ∈ strip s, |dt s f z| ≤ g z) :
    xt s 4 ⊤ f ^ 4 ≤ eLpNorm (initial f) 4 volume ^ 4 +
      4 * eLpNorm (fun z => f z^3) 2 (slab s) * eLpNorm g 2 (slab s) := by
  have hh : ContinuousOn (fun z => 4 * f z^3 * g z) (strip s) :=
    ((hf.continuousOn.pow 3).const_mul 4).mul hg
  have hd (z) (hz : z ∈ strip s) : |dt s (fun q => f q^4) z| ≤ 4 * f z^3 * g z := by
    have he := ((has_dt hf hz.1 z.2).fun_pow 4).derivWithin (uniqueDiffOn_Icc hs _ hz.1)
    have h₀ := hn z hz
    unfold dt
    rw [he,Nat.cast_ofNat,show 4-1 = (3:ℕ) by norm_num,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ 4 * f z^3)]
    exact mul_le_mul_of_nonneg_left (hb z hz) (by positivity)
  rw [xt_eq hs hf.continuousOn,fourth_norm,fourth_norm]
  simp only [enorm_eq_self]
  refine (power_estimate (p := 4) (by norm_num) hs hf.continuousOn hn hh
    (fun _ ht => time_increment hs (hf.pow 4) hh hd ht)).trans
      (add_le_add le_rfl ?_)
  simpa only [Nat.cast_ofNat] using product_one
    (measurable (f := fun z => f z^3) (hf.continuousOn.pow 3)) (measurable hg) 4

theorem fourth_power (hs : 0 < s) (hf : ContDiffOn ℝ 1 f (strip s))
    (hn : ∀ z ∈ strip s, 0 ≤ f z)
    (hk : IsCompact K) (hoff : ∀ t ∈ Icc 0 s, ∀ x ∉ K, f (t,x) = 0)
    (hg : ContinuousOn g (strip s)) (hb : ∀ z ∈ strip s, |dt s f z| ≤ g z)
    (ha : ContinuousOn a (strip s))
    (hd : ∀ t ∈ Icc 0 s, ∀ x, ‖fderiv ℝ (fun y => f (t,y)) x‖ ≤ a (t,x)) :
    xt s 4 ⊤ f ^ 4 ≤ eLpNorm (initial f) 4 volume ^ 4 +
      12 * xt s 4 ⊤ f ^ 2 * eLpNorm a 2 (slab s) * eLpNorm g 2 (slab s) := by
  have hh (t) (ht : t ∈ Icc 0 s) : HasCompactSupport (fun x => f (t,x)) :=
    HasCompactSupport.of_support_subset_isCompact hk fun x hx =>
      by_contra (fun he => hx (hoff t ht x he))
  refine (fourth_time hs hf hn hg hb).trans (add_le_add le_rfl
    (mul_le_mul_left ((mul_le_mul_right (cube hs hf hh ha hd) _).trans_eq ?_) _))
  ring

end Curvature.Optical.RaySup
