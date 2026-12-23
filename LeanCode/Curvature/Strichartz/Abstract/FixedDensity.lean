import Curvature.Strichartz.Abstract.Tests

/-!
# Measurability in a fixed slice chart

Lemma `st:strichartz-abs-b:fixed-density`. All slice measures have a jointly measurable
density with respect to one sigma-finite measure. Tonelli's theorem for the fixed product gives
the product measure, and the bounded windows, the spanning sets and the sublevel sets of the
density give the exhaustion. The positivity of the density is not used.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Strichartz.Abstract

variable {X : Type*} [MeasurableSpace X] {I : Set ℝ} (μ : Measure X) (ρ : I × X → ℝ)

/-- The slice measure with density `ρ(t,·)`. -/
def densitySlice (t : I) : Measure X := μ.withDensity fun x => ENNReal.ofReal (ρ (t,x))

/-- The product measure with density `ρ`. -/
def densityProduct : Measure (I × X) :=
  ((timeMeasure I).prod μ).withDensity fun z => ENNReal.ofReal (ρ z)

variable [SigmaFinite μ] (hI : I.OrdConnected) {ρ} (hρ : Measurable ρ)
include hI hρ

theorem density_slices : Slices I (densitySlice μ ρ) (densityProduct μ ρ) where
  interval := hI
  sigmaFinite _ := SigmaFinite.withDensity_ofReal _
  measurable G hG := by
    have h (t : I) : ∫⁻ x, G (t,x) ∂densitySlice μ ρ t =
        ∫⁻ x, ENNReal.ofReal (ρ (t,x)) * G (t,x) ∂μ :=
      density μ (hρ.comp measurable_prodMk_left).ennreal_ofReal (hG.comp measurable_prodMk_left)
    have hm : Measurable fun z : I × X => ENNReal.ofReal (ρ z) * G z := hρ.ennreal_ofReal.mul hG
    exact hm.lintegral_prod_right'.aemeasurable.congr (.of_forall fun t => (h t).symm)
  tonelli G hG := by
    have hm : Measurable fun z : I × X => ENNReal.ofReal (ρ z) * G z := hρ.ennreal_ofReal.mul hG
    rw [densityProduct,density _ hρ.ennreal_ofReal hG,lintegral_prod _ hm.aemeasurable]
    exact lintegral_congr fun t => (density μ (hρ.comp measurable_prodMk_left).ennreal_ofReal
      (hG.comp measurable_prodMk_left)).symm

/-- The exhaustion by bounded windows, spanning sets and sublevel sets of the density. -/
theorem density_exhausted : Exhausted (densityProduct μ ρ) := by
  let Ω (m : ℕ) : Set (I × X) := {z | |z.1.val| ≤ m ∧ z.2 ∈ spanningSets μ m ∧ ρ z ≤ m}
  let J (m : ℕ) : Set ℝ := I ∩ Icc (-m) m
  have hw (m : ℕ) : Window I (J m) := ⟨hI.inter ordConnected_Icc,inter_subset_left,
    (Metric.isBounded_Icc _ _).subset inter_subset_right⟩
  have hm (m : ℕ) : MeasurableSet (Ω m) :=
    (measurableSet_le (continuous_abs.measurable.comp (measurable_subtype_coe.comp measurable_fst))
      measurable_const).inter
        ((measurable_snd (measurableSet_spanningSets μ m)).inter
          (measurableSet_le hρ measurable_const))
  have ho (m : ℕ) (z : I × X) (hz : z ∈ Ω m) : z.1.val ∈ J m := ⟨z.1.property,abs_le.mp hz.1⟩
  refine ⟨Ω,J,fun m n h z hz => ?_,hm,hw,ho,fun m => ?_,eq_univ_of_forall fun z => ?_⟩
  · have hc : (m : ℝ) ≤ n := Nat.cast_le.mpr h
    exact ⟨hz.1.trans hc,monotone_spanningSets μ h hz.2.1,hz.2.2.trans hc⟩
  · have hs : Ω m ⊆ (Subtype.val ⁻¹' J m : Set I) ×ˢ spanningSets μ m :=
      fun z hz => ⟨ho m z hz,hz.2.1⟩
    have h₁ := (density_slices μ hI hρ).window_measure (hw m)
    rw [densityProduct,withDensity_apply _ (hm m)]
    calc ∫⁻ z in Ω m, ENNReal.ofReal (ρ z) ∂(timeMeasure I).prod μ
        ≤ ∫⁻ _ in Ω m, ENNReal.ofReal m ∂(timeMeasure I).prod μ :=
          setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal hz.2.2
      _ = ENNReal.ofReal m * (timeMeasure I).prod μ (Ω m) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal m * (volume (J m) * μ (spanningSets μ m)) := by
          refine mul_le_mul_right ((measure_mono hs).trans_eq ?_) _
          rw [Measure.prod_prod,h₁.1]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top h₁.2 (measure_spanningSets_lt_top μ m))
  · obtain ⟨m,hm⟩ := exists_nat_ge (max |z.1.val| (ρ z))
    refine mem_iUnion.mpr ⟨max m (spanningSetsIndex μ z.2),?_,?_,?_⟩
    · exact ((le_max_left _ _).trans hm).trans (Nat.cast_le.mpr (le_max_left _ _))
    · exact mem_spanningSets_of_index_le μ z.2 (le_max_right _ _)
    · exact ((le_max_right _ _).trans hm).trans (Nat.cast_le.mpr (le_max_left _ _))

/-- The data with a jointly measurable slice density satisfy (S2)–(S7). -/
theorem fixed_density {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ∀ t : I, H →L[ℂ] Lp ℂ 2 (densitySlice μ ρ t)) (hU : ∀ h, ∃ v, Realizes U h v) :
    Setting I (densitySlice μ ρ) (densityProduct μ ρ) U ∧ Exhausted (densityProduct μ ρ) ∧
      ∀ F, Test (densityProduct μ ρ) F →
        (∀ p : ℝ, 1 ≤ p →
          AEMeasurable (sliceNorm (densitySlice μ ρ) F (ENNReal.ofReal p)) (timeMeasure I) ∧
          ∫⁻ s, sliceNorm (densitySlice μ ρ) F (ENNReal.ofReal p) s ^ p ∂timeMeasure I < ⊤) ∧
        NullMeasurableSet (infiniteTimes (densitySlice μ ρ) F) (timeMeasure I) ∧
        timeMeasure I (infiniteTimes (densitySlice μ ρ) F) = 0 := by
  have S := density_slices μ hI hρ
  exact ⟨⟨S,hU⟩,density_exhausted μ hI hρ,fun F hF => S.test_slices hF⟩

end Curvature.Strichartz.Abstract
