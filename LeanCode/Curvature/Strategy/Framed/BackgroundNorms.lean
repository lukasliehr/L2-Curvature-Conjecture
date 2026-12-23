import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Integration facts for the optical traces

Remark `st:fd149-2:background`. The four items on increments over closed intervals, on iterated
integrals in two σ-finite factors, on the Hölder inequality with monotone and dominated limits,
and on the separability of the real `L²` space are the cited statements of the library.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Curvature.Strategy.Framed.BackgroundNorms

section Increments

/-- Item 1. A continuous function has the increment of an interval integrable derivative. -/
theorem increment {r s : ℝ} (h : r ≤ s) {F f : ℝ → ℝ} (hF : ContinuousOn F (Icc r s))
    (hd : ∀ t ∈ Ioo r s, HasDerivAt F (f t) t) (hi : IntervalIntegrable f volume r s) :
    ∫ t in r..s, f t = F s - F r :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hF hd hi

/-- Item 1. A derivative which is continuous up to the endpoints is interval integrable. -/
theorem continuous_increment {r s : ℝ} (h : r ≤ s) {F f : ℝ → ℝ} (hF : ContinuousOn F (Icc r s))
    (hd : ∀ t ∈ Ioo r s, HasDerivAt F (f t) t) (hf : ContinuousOn f (Icc r s)) :
    IntervalIntegrable f volume r s ∧ ∫ t in r..s, f t = F s - F r := by
  have hi : IntervalIntegrable f volume r s :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le h])
  exact ⟨hi,increment h hF hd hi⟩

/-- Item 1. The interval integral uses `(r,s]`. The endpoints are null and `[r,s]` has measure
`s - r`. -/
theorem interval_measure {r s : ℝ} (h : r ≤ s) (f : ℝ → ℝ) :
    ∫ t in r..s, f t = ∫ t in Ioc r s, f t ∧ (∀ t : ℝ, volume ({t} : Set ℝ) = 0) ∧
      volume (Icc r s) = ENNReal.ofReal (s - r) :=
  ⟨intervalIntegral.integral_of_le h,fun _ => Real.volume_singleton,Real.volume_Icc⟩

end Increments

section Products

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SigmaFinite μ] [SigmaFinite ν]

/-- Item 2. Tonelli in both orders for nonnegative Borel integrands. -/
theorem tonelli {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ ∧
      ∫⁻ z, f z ∂μ.prod ν = ∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν :=
  ⟨lintegral_prod _ hf.aemeasurable,lintegral_prod_symm _ hf.aemeasurable⟩

/-- Item 2. Fubini for absolutely integrable real integrands. -/
theorem fubini {f : X × Y → ℝ} (hf : Integrable f (μ.prod ν)) :
    ∫ z, f z ∂μ.prod ν = ∫ x, ∫ y, f (x,y) ∂ν ∂μ := integral_prod _ hf

omit [SigmaFinite μ] in
/-- Item 2. An equality almost everywhere on the product holds on almost every section. -/
theorem sections {E : Type*} {f g : X × Y → E} (h : f =ᵐ[μ.prod ν] g) :
    ∀ᵐ x ∂μ, (fun y => f (x,y)) =ᵐ[ν] fun y => g (x,y) := Measure.ae_ae_of_ae_prod h

/-- Item 2. The change of the factor order. -/
theorem swap : (μ.prod ν).map Prod.swap = ν.prod μ := Measure.prod_swap

end Products

section Limits

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Item 3. Hölder for extended integrals with conjugate exponents greater than one. -/
theorem holder {p q : ℝ} (h : p.HolderConjugate q) {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) : ∫⁻ x, (f * g) x ∂μ ≤
      (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) * (∫⁻ x, g x ^ q ∂μ) ^ (1 / q) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq μ h hf hg

/-- Item 3. Monotone convergence. -/
theorem monotone_limit {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (hm : Monotone f) :
    ∫⁻ x, ⨆ n, f n x ∂μ = ⨆ n, ∫⁻ x, f n x ∂μ := lintegral_iSup hf hm

/-- Item 3. Dominated convergence for real functions. -/
theorem dominated {f : ℕ → X → ℝ} {g F : X → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg : Integrable g μ) (hb : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ g x)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) :=
  tendsto_integral_of_dominated_convergence g hf hg hb h

end Limits

section Separable

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Item 4. A σ-finite measure on a countably generated space is separable. -/
theorem separable_measure [MeasurableSpace.CountablyGenerated X] [SigmaFinite μ] :
    MeasureTheory.IsSeparable μ := inferInstance

/-- Item 4. The real `L²` space of a separable measure is second countable and separable. -/
theorem separable_square [MeasureTheory.IsSeparable μ] :
    SecondCountableTopology (Lp ℝ 2 μ) ∧ SeparableSpace (Lp ℝ 2 μ) := by
  haveI : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have h : SecondCountableTopology (Lp ℝ 2 μ) := Lp.SecondCountableTopology
  exact ⟨h,inferInstance⟩

end Separable
end Curvature.Strategy.Framed.BackgroundNorms
