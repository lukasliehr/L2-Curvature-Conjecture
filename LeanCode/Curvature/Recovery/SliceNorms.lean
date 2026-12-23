import Curvature.Measure.SliceMeasurable.Interval
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Slice norms in product charts

Lemma `st:fd178-1:measures`. On a closed interval times a base space, a slice carries a
continuous positive density `ρ` and the product the density `wρ` with `1/2 ≤ w ≤ 1`. For a
finite exponent the slice norm is measurable by Tonelli, and the two integrals of the power
are comparable. At the infinite exponent a positive density charges each open set, so all
essential suprema of a continuous array are ordinary suprema. The base is any second countable
space whose reference measure charges every nonempty open set, for instance `ℝ²` or `ℝ³`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Recovery.SliceNorms

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasureSpace X]
  [BorelSpace X] [SFinite (volume : Measure X)] [(volume : Measure X).IsOpenPosMeasure]
  {a b : ℝ} {W : Type*} [NormedAddCommGroup W]

/-- Lebesgue measure on the closed interval, as a subtype. -/
abbrev dt (a b : ℝ) : Measure (Icc a b) := volume.comap Subtype.val

/-- The slice measure `ρ(t,x) dx`. -/
def slice (ρ : Icc a b × X → ℝ) (t : Icc a b) : Measure X :=
  volume.withDensity fun x => ENNReal.ofReal (ρ (t,x))

/-- The product measure of density `wρ` relative to `dt ⊗ dx`. -/
def bulk (w ρ : Icc a b × X → ℝ) : Measure (Icc a b × X) :=
  ((dt a b).prod volume).withDensity fun z => ENNReal.ofReal (w z * ρ z)

/-- The extended slice norm. -/
def norm (ρ : Icc a b × X → ℝ) (p : ℝ≥0∞) (f : Icc a b × X → W) (t : Icc a b) : ℝ≥0∞ :=
  eLpNorm (fun x => f (t,x)) p (slice ρ t)

variable {ρ w : Icc a b × X → ℝ} {f : Icc a b × X → W} {p : ℝ≥0∞}

omit [SecondCountableTopology X] [SFinite (volume : Measure X)] in
theorem slice_open (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 < ρ z) (t : Icc a b) :
    (slice ρ t).IsOpenPosMeasure :=
  (withDensity_absolutelyContinuous' (hρ.comp (by fun_prop :
    Continuous fun x : X => (t,x))).measurable.ennreal_ofReal.aemeasurable
      (.of_forall fun x => (ENNReal.ofReal_pos.mpr (hρ₀ (t,x))).ne')).isOpenPosMeasure

theorem time_open (hab : a < b) : (dt a b).IsOpenPosMeasure := by
  haveI : Nontrivial (⟨Icc a b,ordConnected_Icc⟩ : Time.Interval) :=
    ⟨⟨a,left_mem_Icc.mpr hab.le⟩,⟨b,right_mem_Icc.mpr hab.le⟩,
      fun h => hab.ne (congrArg Subtype.val h)⟩
  exact SliceMeasurable.time_open_pos ⟨Icc a b,ordConnected_Icc⟩

instance : IsFiniteMeasure (dt a b) := ⟨by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,image_univ,
    Subtype.range_coe]
  exact measure_Icc_lt_top⟩

theorem bulk_open (hab : a < b) (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 < ρ z) (hw : Continuous w)
    (hw₀ : ∀ z, 0 < w z) : (bulk w ρ).IsOpenPosMeasure := by
  haveI := time_open hab
  exact (withDensity_absolutelyContinuous' (hw.mul hρ).measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun z => (ENNReal.ofReal_pos.mpr (mul_pos (hw₀ z) (hρ₀ z))).ne')).isOpenPosMeasure

omit [SecondCountableTopology X] [SFinite (volume : Measure X)] in
/-- At the infinite exponent the slice norm is the pointwise supremum at every time. -/
theorem norm_top (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 < ρ z) (hf : Continuous f) (t : Icc a b) :
    norm ρ ⊤ f t = ⨆ x, ‖f (t,x)‖ₑ := by
  haveI := slice_open hρ hρ₀ t
  rw [norm,eLpNorm_exponent_top]
  exact SliceMeasurable.essSup_eq_iSup _ (hf.comp (by fun_prop :
    Continuous fun x : X => (t,x))).enorm.lowerSemicontinuous

omit [SecondCountableTopology X] [SFinite (volume : Measure X)]
  [(volume : Measure X).IsOpenPosMeasure] in
/-- The power of a finite slice norm is an integral over the slice. -/
theorem norm_power (hρ : Continuous ρ) (hf : Continuous f) (hp : 1 ≤ p) (ht : p ≠ ⊤)
    (t : Icc a b) : norm ρ p f t ^ p.toReal =
      ∫⁻ x, ENNReal.ofReal (ρ (t,x)) * ‖f (t,x)‖ₑ ^ p.toReal := by
  have h₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos h₀ ht
  have hc : Continuous fun x : X => (t,x) := by fun_prop
  have h₁ : Measurable fun x => ENNReal.ofReal (ρ (t,x)) :=
    (hρ.comp hc).measurable.ennreal_ofReal
  have h₂ : Measurable fun x => ‖f (t,x)‖ₑ ^ p.toReal :=
    (hf.comp hc).enorm.measurable.pow_const _
  rw [norm,eLpNorm_eq_lintegral_rpow_enorm_toReal h₀ ht,← ENNReal.rpow_mul,
    one_div_mul_cancel hr.ne',ENNReal.rpow_one,slice,
    lintegral_withDensity_eq_lintegral_mul _ h₁ h₂]
  rfl

omit [SFinite (volume : Measure X)] [(volume : Measure X).IsOpenPosMeasure] in
theorem measurable_integrand (hρ : Continuous ρ) (hf : Continuous f) (r : ℝ) :
    Measurable fun z => ENNReal.ofReal (ρ z) * ‖f z‖ₑ ^ r :=
  hρ.measurable.ennreal_ofReal.mul (hf.enorm.measurable.pow_const r)

/-- The slice norm is Borel in time. -/
theorem measurable_norm (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 < ρ z) (hf : Continuous f)
    (hp : 1 ≤ p) : Measurable (norm ρ p f) := by
  rcases eq_or_ne p ⊤ with rfl | ht
  · rw [funext (norm_top hρ hρ₀ hf)]
    exact (lowerSemicontinuous_iSup fun x => (hf.comp (by fun_prop :
      Continuous fun t : Icc a b => (t,x))).enorm.lowerSemicontinuous).measurable
  · have hr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
    have h : norm ρ p f = fun t => (∫⁻ x, ENNReal.ofReal (ρ (t,x)) *
        ‖f (t,x)‖ₑ ^ p.toReal) ^ (p.toReal)⁻¹ := by
      funext t
      rw [← norm_power hρ hf hp ht,ENNReal.rpow_rpow_inv hr.ne']
    rw [h]
    exact (measurable_integrand hρ hf p.toReal).lintegral_prod_right'.pow_const _

/-- The time essential supremum of the slice suprema is the essential supremum on the product,
and both are the pointwise supremum. -/
theorem essSup_norm (hab : a < b) (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 < ρ z) (hw : Continuous w)
    (hw₀ : ∀ z, 0 < w z) (hf : Continuous f) :
    essSup (norm ρ ⊤ f) (dt a b) = eLpNorm f ⊤ (bulk w ρ) ∧
      eLpNorm f ⊤ (bulk w ρ) = ⨆ z, ‖f z‖ₑ := by
  haveI := time_open hab
  haveI := bulk_open hab hρ hρ₀ hw hw₀
  have h : eLpNorm f ⊤ (bulk w ρ) = ⨆ z, ‖f z‖ₑ := by
    rw [eLpNorm_exponent_top]
    exact SliceMeasurable.essSup_eq_iSup _ hf.enorm.lowerSemicontinuous
  refine ⟨?_,h⟩
  rw [h,iSup_prod,funext (norm_top hρ hρ₀ hf)]
  exact SliceMeasurable.essSup_eq_iSup _ (lowerSemicontinuous_iSup fun x =>
    (hf.comp (by fun_prop : Continuous fun t : Icc a b => (t,x))).enorm.lowerSemicontinuous)

omit [(volume : Measure X).IsOpenPosMeasure] in
/-- The integral of a power over the product, as an iterated integral. -/
theorem bulk_power (hρ : Continuous ρ) (hw : Continuous w) (hf : Continuous f) (r : ℝ) :
    ∫⁻ z, ‖f z‖ₑ ^ r ∂bulk w ρ =
      ∫⁻ t, ∫⁻ x, ENNReal.ofReal (w (t,x) * ρ (t,x)) * ‖f (t,x)‖ₑ ^ r ∂volume ∂dt a b := by
  have h₁ : Measurable fun z => ENNReal.ofReal (w z * ρ z) :=
    (hw.mul hρ).measurable.ennreal_ofReal
  have h₂ : Measurable fun z => ‖f z‖ₑ ^ r := hf.enorm.measurable.pow_const _
  rw [bulk,lintegral_withDensity_eq_lintegral_mul _ h₁ h₂]
  exact lintegral_prod _ (h₁.mul h₂).aemeasurable

omit [(volume : Measure X).IsOpenPosMeasure] in
/-- The two integrals of the power of a finite norm are comparable. -/
theorem bulk_bounds (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 < ρ z) (hw : Continuous w)
    (hw₁ : ∀ z, w z ∈ Icc (1/2 : ℝ) 1) (hf : Continuous f) (hp : 1 ≤ p) (ht : p ≠ ⊤) :
    (1/2) * ∫⁻ t, norm ρ p f t ^ p.toReal ∂dt a b ≤ ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂bulk w ρ ∧
      ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂bulk w ρ ≤ ∫⁻ t, norm ρ p f t ^ p.toReal ∂dt a b := by
  have hm := measurable_integrand hρ hf p.toReal
  simp only [norm_power hρ hf hp ht]
  rw [bulk_power hρ hw hf]
  constructor
  · rw [← lintegral_const_mul _ hm.lintegral_prod_right']
    refine lintegral_mono fun t => ?_
    have ht : Measurable fun x => ENNReal.ofReal (ρ (t,x)) * ‖f (t,x)‖ₑ ^ p.toReal :=
      hm.comp measurable_prodMk_left
    dsimp only
    rw [← lintegral_const_mul _ ht]
    refine lintegral_mono fun x => ?_
    dsimp only
    rw [← mul_assoc]
    refine mul_le_mul_left ?_ _
    have h : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos,ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
    rw [h,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hw₁ (t,x)).1 (hρ₀ (t,x)).le)
  · refine lintegral_mono fun t => lintegral_mono fun x => mul_le_mul_left ?_ _
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hρ₀ (t,x)).le (hw₁ (t,x)).2)

/-- **Lemma** `st:fd178-1:measures`. The array `f` is continuous with values in any normed
group, in particular in a finite-dimensional Euclidean space. -/
theorem slice_norms (hab : a < b) (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 < ρ z) (hw : Continuous w)
    (hw₁ : ∀ z, w z ∈ Icc (1/2 : ℝ) 1) (hf : Continuous f) (hp : 1 ≤ p) :
    Measurable (norm ρ p f) ∧
    (∀ t, norm ρ ⊤ f t = ⨆ x, ‖f (t,x)‖ₑ) ∧
    essSup (norm ρ ⊤ f) (dt a b) = eLpNorm f ⊤ (bulk w ρ) ∧
    (p ≠ ⊤ →
      (1/2) * ∫⁻ t, norm ρ p f t ^ p.toReal ∂dt a b ≤ ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂bulk w ρ ∧
      ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂bulk w ρ ≤ ∫⁻ t, norm ρ p f t ^ p.toReal ∂dt a b) ∧
    (eLpNorm f p (bulk w ρ) < ⊤ → ∀ᵐ t ∂dt a b, norm ρ p f t < ⊤) := by
  have hw₀ (z : Icc a b × X) : 0 < w z := one_half_pos.trans_le (hw₁ z).1
  have he := essSup_norm hab hρ hρ₀ hw hw₀ hf
  refine ⟨measurable_norm hρ hρ₀ hf hp,norm_top hρ hρ₀ hf,he.1,
    fun ht => bulk_bounds hρ hρ₀ hw hw₁ hf hp ht,fun h => ?_⟩
  rcases eq_or_ne p ⊤ with rfl | ht
  · rw [← he.1] at h
    exact (ae_le_essSup (f := norm ρ ⊤ f)).mono fun t ht => ht.trans_lt h
  have hr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  have hi : ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂bulk w ρ < ⊤ :=
    lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (zero_lt_one.trans_le hp).ne' ht h
  have hb := (bulk_bounds hρ hρ₀ hw hw₁ hf hp ht).1.trans_lt hi
  have hn : ∫⁻ t, norm ρ p f t ^ p.toReal ∂dt a b ≠ ⊤ := fun h => by
    rw [h,ENNReal.mul_top (by norm_num)] at hb
    exact lt_irrefl _ hb
  refine (ae_lt_top ((measurable_norm hρ hρ₀ hf hp).pow_const _) hn).mono fun t h => ?_
  exact (ENNReal.rpow_lt_top_iff_of_pos hr).mp h

end Curvature.Recovery.SliceNorms
