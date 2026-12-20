import Curvature.Geometry.ObserverMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Extended observer sizes

The mixed tensor length is real, the integral is nonnegative, and the outer
square root is taken in the extended nonnegative reals. An observer or tensor
defined only on a measurable conull set needs no arbitrary value on its complement.
-/

open Filter Module Set MeasureTheory
open scoped ENNReal Manifold

noncomputable section

namespace Curvature.IsLorentzian

open Observer

variable {E H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [FiniteDimensional ℝ E] {g : BilinearField I M}
    {r s : ℕ} [MeasurableSpace X] {j : X → M}
    {T : ∀ x, TangentSpace I (j x)}
    {F G : ∀ x, Tensor (TangentSpace I (j x)) r s}

theorem observerNorm_laws (hg : IsLorentzian I g) {p : M} {v : TangentSpace I p}
    (ht : g p v v = -1) (F G : Tensor (TangentSpace I p) r s) (c : ℝ) :
    (hg.observerNorm ht F = 0 ↔ F = 0) ∧
    hg.observerNorm ht (F + G) ≤ hg.observerNorm ht F + hg.observerNorm ht G ∧
    hg.observerNorm ht (c • F) = |c| * hg.observerNorm ht F := by
  obtain ⟨_, hb⟩ := hg.frame p
  obtain ⟨b, hv, h⟩ := hb.adapt (hg.symm p) ht
  have he (i j) : hg.observerFlat ht (b i) (b j) = if i = j then 1 else 0 := by
    have H := h.ortho i j
    rw [hv] at H
    exact H
  exact Tensor.metricNorm_properties he F G c

/-- The nonnegative integral can take value infinity. -/
def observerL2 (hg : IsLorentzian I g) (ht : ∀ x, g (j x) (T x) (T x) = -1)
    (F : ∀ x, Tensor (TangentSpace I (j x)) r s) (μ : Measure X) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (hg.observerSquared (ht x) (F x)) ∂μ) ^ (1 / 2 : ℝ)

theorem observerL2_sq (hg : IsLorentzian I g) (ht : ∀ x, g (j x) (T x) (T x) = -1)
    (F : ∀ x, Tensor (TangentSpace I (j x)) r s) (μ : Measure X) :
    hg.observerL2 ht F μ ^ 2 = ∫⁻ x, ENNReal.ofReal (hg.observerSquared (ht x) (F x)) ∂μ := by
  rw [observerL2, ← ENNReal.rpow_mul_natCast]
  norm_num

theorem observerL2_eq_eLpNorm (hg : IsLorentzian I g) (ht : ∀ x, g (j x) (T x) (T x) = -1)
    (F : ∀ x, Tensor (TangentSpace I (j x)) r s) (μ : Measure X) :
    hg.observerL2 ht F μ = eLpNorm (fun x => hg.observerNorm (ht x) (F x)) 2 μ := by
  rw [observerL2, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat]
  apply congrArg (· ^ (1 / 2 : ℝ))
  apply lintegral_congr
  intro x
  have h : 0 ≤ hg.observerNorm (ht x) (F x) := Real.sqrt_nonneg _
  rw [Real.enorm_of_nonneg h, ENNReal.rpow_two, ← ENNReal.ofReal_pow h, hg.observerNorm_sq]

theorem observerL2_congr_ae (hg : IsLorentzian I g) (ht : ∀ x, g (j x) (T x) (T x) = -1)
    {μ : Measure X} (he : ∀ᵐ x ∂μ, F x = G x) :
    hg.observerL2 ht F μ = hg.observerL2 ht G μ := by
  unfold observerL2
  apply congrArg (· ^ (1 / 2 : ℝ))
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

theorem observerL2_zero_iff (hg : IsLorentzian I g) (ht : ∀ x, g (j x) (T x) (T x) = -1)
    (μ : Measure X) (hm : Measurable (fun x => hg.observerSquared (ht x) (F x))) :
    hg.observerL2 ht F μ = 0 ↔ ∀ᵐ x ∂μ, F x = 0 := by
  rw [observerL2, ENNReal.rpow_eq_zero_iff_of_pos (by norm_num),
    lintegral_eq_zero_iff hm.ennreal_ofReal]
  constructor
  · intro h
    filter_upwards [h] with x hx
    by_contra hn
    exact (hg.observerSquared_positive (ht x) hn).not_ge (ENNReal.ofReal_eq_zero.mp hx)
  · intro h
    filter_upwards [h] with x hx
    simp [hx, observerSquared]

theorem observerL2_add_le (hg : IsLorentzian I g) (ht : ∀ x, g (j x) (T x) (T x) = -1)
    (μ : Measure X) (hf : Measurable (fun x => hg.observerSquared (ht x) (F x)))
    (hg' : Measurable (fun x => hg.observerSquared (ht x) (G x))) :
    hg.observerL2 ht (F + G) μ ≤ hg.observerL2 ht F μ + hg.observerL2 ht G μ := by
  have hF : Measurable (fun x => hg.observerNorm (ht x) (F x)) :=
    Real.continuous_sqrt.measurable.comp hf
  have hG : Measurable (fun x => hg.observerNorm (ht x) (G x)) :=
    Real.continuous_sqrt.measurable.comp hg'
  rw [observerL2_eq_eLpNorm, observerL2_eq_eLpNorm, observerL2_eq_eLpNorm]
  apply le_trans _ (eLpNorm_add_le hF.aestronglyMeasurable hG.aestronglyMeasurable (by norm_num))
  apply eLpNorm_mono
  intro x
  have hpos (v : Tensor (TangentSpace I (j x)) r s) : 0 ≤ hg.observerNorm (ht x) v :=
    Real.sqrt_nonneg _
  simp only [Pi.add_apply, Real.norm_of_nonneg (hpos _),
    Real.norm_of_nonneg (add_nonneg (hpos _) (hpos _))]
  exact (hg.observerNorm_laws (ht x) (F x) (G x) 0).2.1

theorem observerL2_smul (hg : IsLorentzian I g) (ht : ∀ x, g (j x) (T x) (T x) = -1)
    (F : ∀ x, Tensor (TangentSpace I (j x)) r s) (μ : Measure X) (c : ℝ) :
    hg.observerL2 ht (c • F) μ = ENNReal.ofReal |c| * hg.observerL2 ht F μ := by
  have he : (fun x => hg.observerNorm (ht x) ((c • F) x)) =
      |c| • (fun x => hg.observerNorm (ht x) (F x)) :=
    funext fun x => (hg.observerNorm_laws (ht x) (F x) (F x) c).2.2
  rw [observerL2_eq_eLpNorm, observerL2_eq_eLpNorm, he, eLpNorm_const_smul,
    Real.enorm_of_nonneg (abs_nonneg _)]

end Curvature.IsLorentzian

namespace Curvature.Observer

variable {X : Type*} [MeasurableSpace X] {A : Set X}

/-- Extend just the scalar squared length by zero. No choice of a timelike
section on the null complement is needed. -/
def zeroExtend (q : A → ℝ) (x : X) : ℝ := by
  classical
  exact if h : x ∈ A then q ⟨x, h⟩ else 0

theorem zeroExtend_measurable (ha : MeasurableSet A) {q : A → ℝ} (hq : Measurable q) :
    Measurable (zeroExtend q) := by
  classical
  exact hq.dite measurable_const ha

theorem zeroExtend_conull {μ : Measure X} (ha : MeasurableSet A) (he : ∀ᵐ x ∂μ, x ∈ A)
    (q : A → ℝ) :
    (∫⁻ x, ENNReal.ofReal (zeroExtend q x) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (q x) ∂μ.comap (Subtype.val : A → X) := by
  have H := lintegral_subtype_comap (μ := μ) ha (fun x => ENNReal.ofReal (zeroExtend q x))
  rw [Measure.restrict_eq_self_of_ae_mem he] at H
  rw [← H]
  exact lintegral_congr fun x => by simp [zeroExtend]

end Curvature.Observer
