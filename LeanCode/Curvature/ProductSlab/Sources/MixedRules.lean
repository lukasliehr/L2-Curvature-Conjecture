import Curvature.Optical.Lapse.Bounds.Lengths
import Curvature.ProductSlab.Sources.LowLeaf

/-!
# Rules for the mixed norms of continuous arrays

For `st:fd158-1:provisional` and `st:fm158-1:source-products`. Linear majorants with nonnegative
coefficients and at most three arrays, products of all entries, interpolation in the spatial
exponent under a supremum in time, and the reciprocal identities of `p = 42/13`, `s = 14/9`,
`r = 42/41`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Framed (len len_nonneg)
open ProductSlab (TimeNorms.const_mul TimeNorms.mono)

section Exponents

private theorem inverse_sum {a b c : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a.toReal⁻¹ + b.toReal⁻¹ = c.toReal⁻¹) : a⁻¹ + b⁻¹ = c⁻¹ := by
  have ha' := ENNReal.inv_ne_top.mpr ha
  have hb' := ENNReal.inv_ne_top.mpr hb
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨ha',hb'⟩)
    (ENNReal.inv_ne_top.mpr hc),ENNReal.toReal_add ha' hb',ENNReal.toReal_inv,
    ENNReal.toReal_inv,ENNReal.toReal_inv,h]

theorem pE_ne : pE ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num,by norm_num⟩
theorem sE_ne : sE ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num,by norm_num⟩
theorem rE_ne : rE ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num,by norm_num⟩

/-- The exponent `21/10` between two and three. -/
abbrev zE : ℝ≥0∞ := 21/10

theorem zE_ne : zE ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by norm_num,by norm_num⟩

theorem holder_six_seven : (6:ℝ≥0∞)⁻¹ + 7⁻¹ = pE⁻¹ :=
  inverse_sum (by norm_num) (by norm_num) pE_ne
    (by simp only [pE,ENNReal.toReal_div,ENNReal.toReal_ofNat]; norm_num)

theorem holder_two_seven : (2:ℝ≥0∞)⁻¹ + 7⁻¹ = sE⁻¹ :=
  inverse_sum (by norm_num) (by norm_num) sE_ne
    (by simp only [sE,ENNReal.toReal_div,ENNReal.toReal_ofNat]; norm_num)

theorem holder_three_p : (3:ℝ≥0∞)⁻¹ + pE⁻¹ = sE⁻¹ :=
  inverse_sum (by norm_num) pE_ne sE_ne
    (by simp only [pE,sE,ENNReal.toReal_div,ENNReal.toReal_ofNat]; norm_num)

theorem holder_three_s : (3:ℝ≥0∞)⁻¹ + sE⁻¹ = rE⁻¹ :=
  inverse_sum (by norm_num) sE_ne rE_ne
    (by simp only [rE,sE,ENNReal.toReal_div,ENNReal.toReal_ofNat]; norm_num)

theorem holder_six_p : (6:ℝ≥0∞)⁻¹ + pE⁻¹ = zE⁻¹ :=
  inverse_sum (by norm_num) pE_ne zE_ne
    (by simp only [pE,zE,ENNReal.toReal_div,ENNReal.toReal_ofNat]; norm_num)

theorem holder_two_z : (2:ℝ≥0∞)⁻¹ + zE⁻¹ = rE⁻¹ :=
  inverse_sum (by norm_num) zE_ne rE_ne
    (by simp only [rE,zE,ENNReal.toReal_div,ENNReal.toReal_ofNat]; norm_num)

private theorem one_le_ratio (a c : ℕ) (h : c ≤ a) (hc : 0 < c) : (1:ℝ≥0∞) ≤ a / c := by
  rw [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hc.ne')) (.inl (by simp)),one_mul]
  exact_mod_cast h

theorem one_le_pE : 1 ≤ pE := by exact_mod_cast one_le_ratio 42 13 (by norm_num) (by norm_num)
theorem one_le_sE : 1 ≤ sE := by exact_mod_cast one_le_ratio 14 9 (by norm_num) (by norm_num)
theorem one_le_rE : 1 ≤ rE := by exact_mod_cast one_le_ratio 42 41 (by norm_num) (by norm_num)

theorem zE_mem : zE ∈ Icc (2:ℝ≥0∞) 3 := by
  constructor
  · rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by simp))]
    norm_num
  · exact ENNReal.div_le_of_le_mul (by norm_num)

end Exponents

namespace Fields

variable {s : ℝ} {ι ι₁ ι₂ ι₃ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
  {B : Fields s} {W : ι → ChartPoint → ℝ} {U : ι₁ → ChartPoint → ℝ} {V : ι₂ → ChartPoint → ℝ}
  {V' : ι₃ → ChartPoint → ℝ} {h z h₁ h₂ z₀ z₁ z₂ : ℝ≥0∞} {a b c : ℝ}

theorem len_continuousOn (hU : ∀ i, ContinuousOn (U i) (slab s)) :
    ContinuousOn (len U) (slab s) :=
  (continuousOn_finsetSum _ fun i _ => (hU i).pow 2).sqrt

theorem len_unit (f : ChartPoint → ℝ) (y : ChartPoint) : len (fun _ : Unit => f) y = |f y| :=
  DivCurl.arrayNorm_scalar (f y)

/-- An entry is at most the length. -/
theorem entry_le_len (U : ι₁ → ChartPoint → ℝ) (i : ι₁) (y : ChartPoint) : |U i y| ≤ len U y :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => U j y ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

theorem MetricFamily.mixed_scale (H : B.MetricFamily) (hV : BorelArray s V) (hc : 0 ≤ c)
    (hh : h ≠ 0) (hU : ∀ y ∈ slab s, len U y ≤ c * len V y) :
    B.mixed h z U ≤ ENNReal.ofReal c * B.mixed h z V := by
  rw [mixed_leafSize,mixed_leafSize,← TimeNorms.const_mul (H.leafSize_aemeasurable hV z) hh]
  exact TimeNorms.mono ((ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
    leafSize_scale ht hc hU)

/-- A linear majorant with three arrays. -/
theorem MetricFamily.mixed_three (H : B.MetricFamily) (hU : ∀ i, ContinuousOn (U i) (slab s))
    (hV : ∀ i, ContinuousOn (V i) (slab s)) (hV' : ∀ i, ContinuousOn (V' i) (slab s))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hz : 1 ≤ z) (hh : 1 ≤ h)
    (hW : ∀ y ∈ slab s, len W y ≤ a * len U y + b * len V y + c * len V' y) :
    B.mixed h z W ≤ ENNReal.ofReal a * B.mixed h z U + ENNReal.ofReal b * B.mixed h z V +
      ENNReal.ofReal c * B.mixed h z V' := by
  have hh₀ : h ≠ 0 := (zero_lt_one.trans_le hh).ne'
  let F : Fin 3 → ChartPoint → ℝ :=
    ![fun y => a * len U y,fun y => b * len V y,fun y => c * len V' y]
  have hF (j : Fin 3) : ContinuousOn (F j) (slab s) := by
    fin_cases j
    exacts [continuousOn_const.mul (len_continuousOn hU),
      continuousOn_const.mul (len_continuousOn hV),continuousOn_const.mul (len_continuousOn hV')]
  have hs := H.mixed_sum (Q := fun (j : Fin 3) (_ : Unit) => F j) (W := W) (z := z) (h := h)
    (fun j => .of_continuous fun _ => hF j) (fun y hy => (hW y hy).trans ?_) hz hh
  · rw [Fin.sum_univ_three] at hs
    refine hs.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · exact H.mixed_scale (.of_continuous hU) ha hh₀ fun y _ => (len_unit _ y).trans_le
        (abs_of_nonneg (mul_nonneg ha (len_nonneg U y))).le
    · exact H.mixed_scale (.of_continuous hV) hb hh₀ fun y _ => (len_unit _ y).trans_le
        (abs_of_nonneg (mul_nonneg hb (len_nonneg V y))).le
    · exact H.mixed_scale (.of_continuous hV') hc hh₀ fun y _ => (len_unit _ y).trans_le
        (abs_of_nonneg (mul_nonneg hc (len_nonneg V' y))).le
  · rw [Fin.sum_univ_three]
    simp only [len_unit]
    exact add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)

/-- A linear majorant with two arrays. -/
theorem MetricFamily.mixed_pair (H : B.MetricFamily) (hU : ∀ i, ContinuousOn (U i) (slab s))
    (hV : ∀ i, ContinuousOn (V i) (slab s)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 1 ≤ z) (hh : 1 ≤ h)
    (hW : ∀ y ∈ slab s, len W y ≤ a * len U y + b * len V y) :
    B.mixed h z W ≤ ENNReal.ofReal a * B.mixed h z U + ENNReal.ofReal b * B.mixed h z V := by
  have h₁ := H.mixed_three (W := W) hU hV hV ha hb le_rfl hz hh fun y hy => by
    rw [zero_mul,add_zero]
    exact hW y hy
  rwa [ENNReal.ofReal_zero,zero_mul,add_zero] at h₁

/-- The array of all products of the entries of two arrays. -/
def tensorArray (U : ι₁ → ChartPoint → ℝ) (V : ι₂ → ChartPoint → ℝ) (p : ι₁ × ι₂)
    (y : ChartPoint) : ℝ := U p.1 y * V p.2 y

theorem len_tensorArray (y : ChartPoint) : len (tensorArray U V) y = len U y * len V y :=
  DivCurl.arrayNorm_product (fun i => U i y) fun i => V i y

omit [Fintype ι₁] [Fintype ι₂] in
theorem tensorArray_continuousOn (hU : ∀ i, ContinuousOn (U i) (slab s))
    (hV : ∀ i, ContinuousOn (V i) (slab s)) (p : ι₁ × ι₂) :
    ContinuousOn (tensorArray U V p) (slab s) := (hU p.1).mul (hV p.2)

theorem MetricFamily.mixed_tensor (H : B.MetricFamily) (hU : ∀ i, ContinuousOn (U i) (slab s))
    (hV : ∀ i, ContinuousOn (V i) (slab s)) (hz : z₁⁻¹ + z₂⁻¹ = z⁻¹) (hh : h₁⁻¹ + h₂⁻¹ = h⁻¹)
    (h₀ : h₁ ≠ 0) (h₀' : h₂ ≠ 0) :
    B.mixed h z (tensorArray U V) ≤ B.mixed h₁ z₁ U * B.mixed h₂ z₂ V :=
  H.mixed_product (.of_continuous hU) (.of_continuous hV)
    (fun y _ => (len_tensorArray y).le) hz hh h₀ h₀'

/-- For `s ≤ 1` the norm in `L²` of the time is at most the essential supremum. -/
theorem mixed_two_top (hs : s ≤ 1) (z : ℝ≥0∞) (U : ι₁ → ChartPoint → ℝ) :
    B.mixed 2 z U ≤ B.mixed ⊤ z U := by
  refine (mixed_two_le z U).trans (mul_le_of_le_one_left' ?_)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_one.mpr hs)

theorem mixed_top_of_leaf {c : ℝ≥0∞} (h : ∀ t ∈ Icc 0 s, B.leafSize t z U ≤ c) :
    B.mixed ⊤ z U ≤ c := by
  rw [mixed_leafSize,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  refine essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)
  exact h t ht

/-- Interpolation in the spatial exponent under a supremum in time. -/
theorem MetricFamily.mixed_between (H : B.MetricFamily) (hU : ∀ i, ContinuousOn (U i) (slab s))
    (h₀ : 1 ≤ z₀) (h₁ : z₀ ≤ z) (h₂ : z ≤ z₁) {c : ℝ≥0∞} (hc₀ : B.mixed ⊤ z₀ U ≤ c)
    (hc₁ : B.mixed ⊤ z₁ U ≤ c) : B.mixed ⊤ z U ≤ c :=
  mixed_top_of_leaf fun _ ht => leafSize_between (.of_continuous hU) ht
    (zero_lt_one.trans_le h₀).ne' h₁ h₂ ((H.leafSize_le hU h₀ ht).trans hc₀)
      ((H.leafSize_le hU (h₀.trans (h₁.trans h₂)) ht).trans hc₁)

end Fields

end Curvature.Optical.Lapse
