import Curvature.Measure.Coarea.Background.Volume
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Real set integrals and suprema

Part 14, `st:fd145-1:integral-background`. Set integrals are integrals for the restricted
measure, so the estimate of an absolute integral has one proof for both. The bounded
function on a set of finite measure and the nonpositive integrand on a closed interval use
the finite integral test and comparison with a constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval
noncomputable section

namespace Curvature.Optical.Section.Integral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

theorem stronglyMeasurable (hf : Measurable f) : AEStronglyMeasurable f μ :=
  hf.aestronglyMeasurable

/-- The finite integral test for a Borel real function. -/
theorem integrable (hf : Measurable f) (h : ∫⁻ x, ENNReal.ofReal |f x| ∂μ < ⊤) :
    Integrable f μ :=
  ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr h⟩

/-- The real integral of a nonnegative function is the real part of the extended one. -/
theorem nonnegative (hf : Integrable f μ) (h : 0 ≤ᵐ[μ] f) :
    ∫ x, f x ∂μ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf h, ENNReal.toReal_ofReal (integral_nonneg_of_ae h)]

theorem projection {F : X → ℝ≥0∞} (hF : Measurable F) : Measurable fun x => (F x).toReal :=
  hF.ennreal_toReal

/-- Restriction, additivity over disjoint Borel sets and sets of measure zero. -/
theorem restriction (hf : Integrable f μ) :
    (∀ s : Set X, IntegrableOn f s μ) ∧
    (∀ s t : Set X, MeasurableSet s → MeasurableSet t → Disjoint s t →
      ∫ x in s ∪ t, f x ∂μ = (∫ x in s, f x ∂μ) + ∫ x in t, f x ∂μ) ∧
    ∀ s : Set X, μ s = 0 → ∫ x in s, f x ∂μ = 0 :=
  ⟨fun _ => hf.integrableOn, fun _ _ _ ht h => setIntegral_union h ht hf.integrableOn hf.integrableOn,
    fun _ => setIntegral_measure_zero f⟩

/-- Additivity only needs integrability on the two sets. -/
theorem union {s t : Set X} (ht : MeasurableSet t) (h : Disjoint s t)
    (hs : IntegrableOn f s μ) (hf : IntegrableOn f t μ) :
    ∫ x in s ∪ t, f x ∂μ = (∫ x in s, f x ∂μ) + ∫ x in t, f x ∂μ := setIntegral_union h ht hs hf

theorem absolute (μ : Measure X) (f : X → ℝ) :
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ ∧ ∀ s : Set X, |∫ x in s, f x ∂μ| ≤ ∫ x in s, |f x| ∂μ :=
  ⟨abs_integral_le_integral_abs, fun _ => abs_integral_le_integral_abs⟩

/-- Monotonicity under inclusion for a nonnegative integrable function. -/
theorem inclusion (hf : Integrable f μ) (h : 0 ≤ f) {s t : Set X} (hs : s ⊆ t) :
    ∫ x in s, f x ∂μ ≤ ∫ x in t, f x ∂μ :=
  setIntegral_mono_set hf.integrableOn (.of_forall h) (.of_forall hs)

/-- A bounded Borel function on a Borel set of finite measure. The extended integral of the
constant bound is `M μ(B)`. -/
theorem bounded {B : Set X} (hB : MeasurableSet B) (hμ : μ B < ⊤) (hf : Measurable f) {M : ℝ}
    (h : ∀ x ∈ B, 0 ≤ f x ∧ f x ≤ M) :
    IntegrableOn f B μ ∧
    ∫⁻ x in B, ENNReal.ofReal |f x| ∂μ ≤ ∫⁻ _ in B, ENNReal.ofReal M ∂μ ∧
    ∫⁻ _ in B, ENNReal.ofReal M ∂μ = ENNReal.ofReal M * μ B ∧
    0 ≤ ∫ x in B, f x ∂μ ∧ ∫ x in B, f x ∂μ ≤ M * μ.real B := by
  have hm : ∫⁻ x in B, ENNReal.ofReal |f x| ∂μ ≤ ∫⁻ _ in B, ENNReal.ofReal M ∂μ :=
    setLIntegral_mono measurable_const fun x hx =>
      ENNReal.ofReal_le_ofReal ((abs_of_nonneg (h x hx).1).trans_le (h x hx).2)
  have hc : ∫⁻ _ in B, ENNReal.ofReal M ∂μ = ENNReal.ofReal M * μ B := setLIntegral_const _ _
  have hi : IntegrableOn f B μ :=
    integrable hf (hm.trans_lt (hc.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ)))
  refine ⟨hi, hm, hc, setIntegral_nonneg hB fun x hx => (h x hx).1, ?_⟩
  refine (setIntegral_mono_on hi (integrableOn_const hμ.ne) hB fun x hx => (h x hx).2).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- Lebesgue measure of intervals and of a point. -/
theorem intervals {q s : ℝ} (_h : q ≤ s) :
    volume (Ioc q s) = ENNReal.ofReal (s-q) ∧ volume (Icc q s) = ENNReal.ofReal (s-q) ∧
      ∀ x : ℝ, volume ({x} : Set ℝ) = 0 :=
  ⟨Real.volume_Ioc, Real.volume_Icc, fun _ => Real.volume_singleton⟩

/-- In split coordinates the mass of a product is the product of the masses. The mass of a
box is the product of the masses of its intervals. Both factors are s-finite. -/
theorem boxes (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (∀ (S : Set (EuclideanSpace ℝ ι)) (T : Set (EuclideanSpace ℝ κ)), MeasurableSet S →
      MeasurableSet T → volume (Coarea.coordinateSplit ι κ ⁻¹' (S ×ˢ T)) = volume S * volume T) ∧
    (∀ a b : ι → ℝ, volume {x : EuclideanSpace ℝ ι | ∀ i, a i ≤ x i ∧ x i ≤ b i} =
      ∏ i, volume (Icc (a i) (b i))) ∧
    SFinite (volume : Measure (EuclideanSpace ℝ ι)) ∧
    SFinite (volume : Measure (EuclideanSpace ℝ κ)) := by
  refine ⟨fun S T hS hT => ?_, fun a b => ?_, inferInstance, inferInstance⟩
  · rw [(Coarea.coordinate_volume ι κ).measure_preimage (hS.prod hT).nullMeasurableSet,
      Measure.prod_prod]
  · simp only [Coarea.box_volume, Real.volume_Icc]

/-- The interval integral in increasing order, and a continuous nonpositive integrand. -/
theorem nonpositive {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, g x = ∫ x in Ioc a b, g x) ∧
    (ContinuousOn g (Icc a b) → (∀ x ∈ Icc a b, g x ≤ 0) →
      IntegrableOn g (Icc a b) ∧ IntervalIntegrable g volume a b ∧ ∫ x in a..b, g x ≤ 0) := by
  refine ⟨intervalIntegral.integral_of_le hab, fun hg hn => ?_⟩
  have hi := hg.integrableOn_compact (μ := volume) isCompact_Icc
  refine ⟨hi, (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi, ?_⟩
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_nonpos measurableSet_Ioc fun x hx => hn x (Ioc_subset_Icc_self hx)

theorem supremum {s : Set ℝ} (hs : s.Nonempty) (hb : BddAbove s) : IsLUB s (sSup s) :=
  isLUB_csSup hs hb

theorem squareRoot : (∀ x y : ℝ, x ≤ y → √x ≤ √y) ∧ ∀ x : ℝ, 0 ≤ x → √x ^ 2 = x :=
  ⟨fun _ _ => Real.sqrt_le_sqrt, fun _ => Real.sq_sqrt⟩

end Curvature.Optical.Section.Integral
