import Curvature.Measure.SliceMeasurable.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Weighted slice norms and bounds at the caps

Parts 15 and 7, `st:fd152-2:slice-bounds` and `st:fd039-1:slice-integral`.
All continuity is relative to the closed interval. Fatou gives lower
semicontinuity even for an infinite integral, and interior Lebesgue
measure charges every nonempty relative open set.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.SliceBounds

local notation "X" => EuclideanSpace ℝ (Fin 3)

variable {a b S p : ℝ}

/-- Lebesgue measure on the interior, carried by the closed interval. -/
def dt (a b : ℝ) : Measure (Icc a b) :=
  (volume.restrict (Ioo a b)).comap Subtype.val

theorem dt_eq (a b : ℝ) : dt a b = volume.comap Subtype.val := by
  rw [dt, restrict_Ioo_eq_restrict_Icc,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_restrict]
  simp

theorem dt_map (a b : ℝ) :
    (dt a b).map Subtype.val = volume.restrict (Ioo a b) := by
  rw [dt_eq, map_comap_subtype_coe measurableSet_Icc, restrict_Ioo_eq_restrict_Icc]

theorem time_sup (hab : a < b) {F : Icc a b → ℝ≥0∞} (hF : LowerSemicontinuous F) :
    (⨆ t, F t) = essSup F (dt a b) := by
  let J : Time.Interval := ⟨Icc a b, ordConnected_Icc⟩
  letI : Nontrivial J := ⟨⟨⟨a, left_mem_Icc.mpr hab.le⟩, ⟨b, right_mem_Icc.mpr hab.le⟩,
    fun h => hab.ne (congrArg Subtype.val h)⟩⟩
  letI : (dt a b).IsOpenPosMeasure := by
    rw [dt_eq]
    exact SliceMeasurable.time_open_pos J
  exact (SliceMeasurable.essSup_eq_iSup _ hF).symm

def integral {T : Type*} (H : T × X → ℝ) (t : T) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (H (t,x))

theorem integral_regular {H : Icc a b × X → ℝ} (hH : Continuous H) :
    Measurable (integral H) ∧ LowerSemicontinuous (integral H) := by
  have hc := ENNReal.continuous_ofReal.comp hH
  refine ⟨hc.measurable.lintegral_prod_right', lowerSemicontinuous_iff_le_liminf.mpr ?_⟩
  intro t
  exact (lintegral_mono fun x =>
    (hc.comp (f := fun u : Icc a b => (u,x))
      (continuous_id.prodMk continuous_const)).lowerSemicontinuous.le_liminf t).trans
    (lintegral_liminf_le fun _ => hc.measurable.comp (measurable_const.prodMk measurable_id))

def size {T : Type*} (J f : T × X → ℝ) (p : ℝ) (t : T) : ℝ≥0∞ :=
  eLpNorm (fun x => f (t,x)) (ENNReal.ofReal p)
    (volume.withDensity fun x => ENNReal.ofReal (J (t,x)))

variable {J f : Icc a b × X → ℝ}

theorem size_regular (hJ : Continuous J) (hf : Continuous f) (hp : 1 ≤ p) :
    Measurable (size J f p) ∧ LowerSemicontinuous (size J f p) := by
  have hp' := zero_lt_one.trans_le hp
  let H (z : Icc a b × X) := J z * ‖f z‖ ^ p
  have hH : Continuous H :=
    hJ.mul ((Real.continuous_rpow_const hp'.le).comp hf.norm)
  have he : size J f p = (fun z : ℝ≥0∞ => z ^ (1 / p)) ∘ integral H := by
    funext t
    have hm : Measurable (fun x => J (t,x)) :=
      hJ.measurable.comp (measurable_const.prodMk measurable_id)
    have hn : Measurable (fun x => f (t,x)) :=
      hf.measurable.comp (measurable_const.prodMk measurable_id)
    rw [size, eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp').ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp'.le,
      lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal (hn.enorm.pow_const _)]
    simp only [Function.comp_apply, integral, Pi.mul_apply, H,
      ENNReal.ofReal_mul' (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'.le, ofReal_norm]
  rw [he]
  obtain ⟨hm,hl⟩ := integral_regular hH
  exact ⟨ENNReal.continuous_rpow_const.measurable.comp hm,
    ENNReal.continuous_rpow_const.comp_lowerSemicontinuous hl
      fun _ _ h => ENNReal.rpow_le_rpow h (by positivity)⟩

/-- Each member has the asserted Borel norm and the same supremum on
the closed interval as the essential supremum on its interior. -/
theorem slice_bounds {ι : Type*} (hab : a < b) (hJ : Continuous J)
    {F : ι → Icc a b × X → ℝ} {P : ι → ℝ}
    (hF : ∀ i, Continuous (F i)) (hp : ∀ i, 1 ≤ P i) (i : ι) :
    Measurable (size J (F i) (P i)) ∧
    (⨆ t, size J (F i) (P i) t) = essSup (size J (F i) (P i)) (dt a b) := by
  obtain ⟨hm, hl⟩ := size_regular hJ (hF i) (hp i)
  exact ⟨hm, time_sup hab hl⟩

/-- The nonnegative slice integral on the closed slab, with no bound
assumed on the two caps. -/
theorem slice_integral (hS : 0 < S) {H : Icc 0 S × X → ℝ} (hH : Continuous H) :
    Measurable (integral H) ∧
    ∀ B : ℝ≥0∞, (∀ᵐ t ∂dt 0 S, integral H t ≤ B) → ∀ t, integral H t ≤ B := by
  obtain ⟨hm,hl⟩ := integral_regular hH
  refine ⟨hm, fun B hb t => (le_iSup (integral H) t).trans ?_⟩
  rw [time_sup hS hl]
  exact essSup_le_of_ae_le B hb

private theorem restrict_continuous {F : ℝ × X → ℝ}
    (hf : ContinuousOn F (Icc a b ×ˢ univ)) :
    Continuous (fun z : Icc a b × X => F (z.1,z.2)) :=
  hf.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z => ⟨z.1.property,trivial⟩)

/-- Ambient time variables with continuity required only over the slab. -/
theorem slice_bounds_on (hab : a < b) {J f : ℝ × X → ℝ}
    (hJ : ContinuousOn J (Icc a b ×ˢ univ)) (hf : ContinuousOn f (Icc a b ×ˢ univ))
    (hp : 1 ≤ p) :
    Measurable (fun t : Icc a b => size J f p t.val) ∧
    (⨆ t ∈ Icc a b, size J f p t) = essSup (size J f p) (volume.restrict (Ioo a b)) := by
  obtain ⟨hm,hl⟩ := size_regular (restrict_continuous hJ) (restrict_continuous hf) hp
  refine ⟨hm, ?_⟩
  rw [← dt_map, (MeasurableEmbedding.subtype_coe measurableSet_Icc).essSup_map_measure,
    ← iSup_subtype'']
  exact time_sup hab hl

theorem slice_integral_on (hS : 0 < S) {H : ℝ × X → ℝ}
    (hH : ContinuousOn H (Icc 0 S ×ˢ univ)) :
    Measurable (fun t : Icc 0 S => integral H t.val) ∧
    ∀ B : ℝ≥0∞, (∀ᵐ t ∂volume.restrict (Ioo 0 S), integral H t ≤ B) →
      ∀ t ∈ Icc 0 S, integral H t ≤ B := by
  obtain ⟨hm,hl⟩ := slice_integral hS (restrict_continuous hH)
  refine ⟨hm, fun B hb t ht => ?_⟩
  rw [← dt_map, (MeasurableEmbedding.subtype_coe measurableSet_Icc).ae_map_iff] at hb
  exact hl B hb ⟨t,ht⟩

end Curvature.SliceBounds
