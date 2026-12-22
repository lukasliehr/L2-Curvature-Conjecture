import Curvature.Strichartz.Maximal.Averages
import Curvature.Strichartz.Maximal.Selection

/-!
# Weak type one for the centred maximal operator

Step 1 of `sc:strichartz:maximal` uses compact tests in an open
superlevel set. Inner regularity then takes their supremum. The
extended estimate applies to locally integrable inputs, so the
large-value part in the next step can be used without a separate
finiteness argument for each cut.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strichartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℂ} {t : ℝ}

theorem triple_ball (x : E) {r : ℝ} (hr : 0 < r) :
    volume (ball x (3*r)) = 3 ^ finrank ℝ E * volume (ball x r) := by
  rw [Measure.addHaar_ball volume _ (by positivity : 0 ≤ 3*r),
    Measure.addHaar_ball volume _ hr.le,ENNReal.ofReal_pow (by positivity : 0 ≤ 3*r),
    ENNReal.ofReal_pow hr.le,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
    ENNReal.ofReal_ofNat,mul_pow,mul_assoc]

theorem large_ball (ht : 0 < t) (x : E) {r : ℝ} (hr : 0 < r)
    (hx : ENNReal.ofReal t < average f r x) :
    volume (ball x (3*r)) ≤ 3 ^ finrank ℝ E / ENNReal.ofReal t *
      ∫⁻ y in ball x r, ‖f y‖ₑ := by
  have hh := (ENNReal.lt_div_iff_mul_lt (.inl (measure_ball_pos _ _ hr).ne')
    (.inl measure_ball_lt_top.ne)).mp hx
  rw [triple_ball x hr,div_eq_mul_inv,mul_assoc]
  apply mul_le_mul_right
  rw [← ENNReal.div_eq_inv_mul]
  exact (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr ht).ne')
    (.inl ENNReal.ofReal_ne_top)).mpr ((mul_comm _ _).trans_le hh.le)

theorem compact_superlevel (ht : 0 < t) {K : Set E} (hK : IsCompact K)
    (h : K ⊆ {x | ENNReal.ofReal t < maximal f x}) :
    volume K ≤ 3 ^ finrank ℝ E / ENNReal.ofReal t * eLpNorm f 1 volume := by
  have hb (x : K) : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal t < average f r x.val := by
    have hx : ENNReal.ofReal t < maximal f x := h x.property
    unfold maximal at hx
    obtain ⟨r,hr⟩ := lt_iSup_iff.mp hx
    obtain ⟨hp,he⟩ := lt_iSup_iff.mp hr
    exact ⟨r,hp,he⟩
  choose r hr he using hb
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun x : K => ball x.val (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
  obtain ⟨S,_,hd,hc⟩ := vitali Subtype.val r F
  refine ((measure_mono (hF.trans hc)).trans (measure_biUnion_finset_le _ _)).trans ?_
  refine (Finset.sum_le_sum (s := S) (fun i _ => large_ball ht i.val (hr i) (he i))).trans ?_
  rw [← Finset.mul_sum,← lintegral_biUnion_finset hd (fun _ _ => measurableSet_ball),
    eLpNorm_one_eq_lintegral_enorm]
  exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

theorem weak_one (hf : LocallyIntegrable f volume) (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < maximal f x} ≤
      3 ^ finrank ℝ E / ENNReal.ofReal t * eLpNorm f 1 volume := by
  rw [(superlevel_open hf _).measure_eq_iSup_isCompact]
  exact iSup_le fun _ => iSup_le fun h => iSup_le fun hK => compact_superlevel ht hK h

theorem split_level (hf : LocallyIntegrable f volume) (hb : Measurable f) (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < maximal f x / 2} ≤
      3 ^ finrank ℝ E / ENNReal.ofReal t *
        ∫⁻ y in {y | ENNReal.ofReal t < ‖f y‖ₑ}, ‖f y‖ₑ := by
  let S := {y | ENNReal.ofReal t < ‖f y‖ₑ}
  have hm : MeasurableSet S := measurableSet_lt measurable_const hb.enorm
  have hi := hf.indicator hm
  have h₀ (x) : maximal (f - S.indicator f) x ≤ ENNReal.ofReal t := by
    apply maximal_bound
    refine .of_forall fun y => ?_
    rw [Pi.sub_apply]
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy,sub_self,enorm_zero]
      exact zero_le
    rw [indicator_of_notMem hy,sub_zero]
    exact not_lt.mp hy
  have hh := weak_one hi ht
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hm,eLpNorm_one_eq_lintegral_enorm] at hh
  refine (measure_mono ?_).trans hh
  intro x hx
  change ENNReal.ofReal t < maximal (S.indicator f) x
  by_contra! h
  have he := (maximal_add hi (f - S.indicator f) x).trans (add_le_add h (h₀ x))
  rw [add_sub_cancel,← mul_two] at he
  exact ((ENNReal.lt_div_iff_mul_lt (.inl (by norm_num : (2:ℝ≥0∞) ≠ 0))
    (.inl (by norm_num))).mp hx).not_ge he

end Curvature.Strichartz
