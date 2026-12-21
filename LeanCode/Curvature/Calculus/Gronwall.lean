import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Gronwall for bounded measurable functions on a closed interval

For `st:fm024-1:gronwall`, only the exponential comparison
function is differentiated. The argument bounds the supremum of
the ratios even when it is not attained. Continuity supplies both
of the analytic hypotheses in `st:fm031-1:integral-gronwall`.
-/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace Curvature.Calculus

variable {a b c d : ℝ} {u : ℝ → ℝ}

theorem integral_gronwall_ae (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hb : BddAbove (u '' Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ u t)
    (he : ∀ t ∈ Icc a b, u t ≤ c + d * ∫ s in a..t, u s) :
    ∀ t ∈ Icc a b, u t ≤ c * Real.exp (d * (t-a)) := by
  obtain ⟨B,hB⟩ := hb
  let M := max c B
  have hM : 0 ≤ M := hc.trans (le_max_left _ _)
  have hu (t) (ht : t ∈ Icc a b) : u t ≤ M :=
    (hB (mem_image_of_mem u ht)).trans (le_max_right _ _)
  have hi : IntegrableOn u (Icc a b) volume := by
    have hh : IntegrableOn (fun _ : ℝ => M) (Icc a b) volume :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    refine Integrable.mono' hh hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (hn t ht)]
    exact hu t ht
  let w (t : ℝ) := Real.exp (d * (t-a))
  have hw (t) : 0 < w t := Real.exp_pos _
  have hw₁ (t) (ht : t ∈ Icc a b) : 1 ≤ w t :=
    Real.one_le_exp (mul_nonneg hd (sub_nonneg.mpr ht.1))
  have hw₂ (t) (ht : t ∈ Icc a b) : w t ≤ w b :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hd)
  have hcw : Continuous w := by unfold w; fun_prop
  have hdw (t) : HasDerivAt w (d * w t) t := by
    simpa only [w,mul_one,mul_comm] using (((hasDerivAt_id' t).sub_const a).const_mul d).exp
  let r (t : ℝ) := u t / w t
  let P := sSup (r '' Icc a b)
  have hr : BddAbove (r '' Icc a b) := by
    refine ⟨M,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (div_le_iff₀ (hw t)).mpr ((hu t ht).trans (le_mul_of_one_le_right hM (hw₁ t ht)))
  have hp (t) (ht : t ∈ Icc a b) : u t ≤ P * w t :=
    (div_le_iff₀ (hw t)).mp (le_csSup hr (mem_image_of_mem r ht))
  have hv (t) (ht : t ∈ Icc a b) : u t ≤ P * w t + c - P := by
    have hui : IntervalIntegrable u volume a t := by
      apply IntegrableOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact hi.mono_set (Icc_subset_Icc_right ht.2)
    have hwi : IntervalIntegrable (fun s => d*w s) volume a t :=
      (continuous_const.mul hcw).intervalIntegrable _ _
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdw s) hwi
    have hl := intervalIntegral.integral_mono_on ht.1 (hui.const_mul d) (hwi.const_mul P)
      (fun s hs => (mul_le_mul_of_nonneg_left (hp s (Icc_subset_Icc_right ht.2 hs)) hd).trans_eq
        (mul_left_comm _ _ _))
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hf,
      show w a = 1 by simp [w]] at hl
    linarith only [he t ht,hl]
  have hpc : P ≤ c := by
    by_contra! hpc
    have hq : P ≤ P - (P-c) / w b := by
      refine csSup_le ((nonempty_Icc.mpr hab).image r) ?_
      rintro _ ⟨t,ht,rfl⟩
      calc
        r t ≤ P - (P-c) / w t := by
          apply (div_le_iff₀ (hw t)).mpr
          rw [sub_mul,div_mul_cancel₀ _ (hw t).ne']
          linarith only [hv t ht]
        _ ≤ P - (P-c) / w b := sub_le_sub_left
          (div_le_div_of_nonneg_left (sub_nonneg.mpr hpc.le) (hw t) (hw₂ t ht)) _
    exact (sub_lt_self _ (div_pos (sub_pos.mpr hpc) (hw b))).not_ge hq
  exact fun t ht => (hp t ht).trans (mul_le_mul_of_nonneg_right hpc (hw t).le)

theorem integral_gronwall (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : NullMeasurable u (volume.restrict (Icc a b)))
    (hb : BddAbove (u '' Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ u t)
    (he : ∀ t ∈ Icc a b, u t ≤ c + d * ∫ s in a..t, u s) :
    ∀ t ∈ Icc a b, u t ≤ c * Real.exp (d * (t-a)) :=
  integral_gronwall_ae hab hc hd hm.aemeasurable.aestronglyMeasurable hb hn he

theorem continuous_gronwall (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : ContinuousOn u (Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ u t)
    (he : ∀ t ∈ Icc a b, u t ≤ c + d * ∫ s in a..t, u s) :
    ∀ t ∈ Icc a b, u t ≤ c * Real.exp (d * (t-a)) :=
  integral_gronwall_ae hab hc hd (hu.aestronglyMeasurable measurableSet_Icc)
    (isCompact_Icc.bddAbove_image hu) hn he

end Curvature.Calculus
