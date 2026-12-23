import Curvature.Geometry.Gram
import Curvature.Optical.Lapse.Leaf.Lengths
import Curvature.ProductSlab.SliceNorms
import Curvature.ProductSlab.Sources.TimeNorms

/-!
# Products and sums of mixed norms

Lemma `st:fd158-1:mixed`. Only the smooth family `g` of positive definite metrics on `[0,s] × ℝ³` is
used, so the lemma is stated for coordinate fields with a hypothesis on `g`. Arrays are Borel on the
closed slab. The norms are extended, and the product and sum bounds need no finiteness. The measure
of the time interval gives the factor `√s`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Bel (ChartPoint ChartSpace ChartSmooth)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Framed (len len_nonneg regular)
open ProductSlab (TimeNorms.holder TimeNorms.sum_le TimeNorms.mono TimeNorms.const_mul
  TimeNorms.measurable_density densityNorm densityNorm_top density_norms)
open Sobolev (axis)

variable {s : ℝ} {ι ι₁ ι₂ κ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂] [Fintype κ]

/-- The finite array `U` is Borel on the closed slab. -/
def BorelArray (s : ℝ) {ι : Type*} (U : ι → ChartPoint → ℝ) : Prop :=
  ∀ i, Measurable ((slab s).restrict (U i))

theorem BorelArray.of_continuous {ι : Type*} {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContinuousOn (U i) (slab s)) : BorelArray s U :=
  fun i => (continuousOn_iff_continuous_restrict.mp (hU i)).measurable

theorem BorelArray.of_measurable {ι : Type*} {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, Measurable (U i)) : BorelArray s U := fun i => (hU i).comp measurable_subtype_coe

private def into (z : Icc 0 s × ChartSpace) : slab s := ⟨(z.1.val,z.2),z.1.property,mem_univ _⟩

private theorem into_measurable : Measurable (into (s := s)) :=
  ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd).subtype_mk

private theorem joint_continuous {F : ChartPoint → ℝ} (hF : ContinuousOn F (slab s)) :
    Continuous fun z : Icc 0 s × ChartSpace => F (z.1.val,z.2) :=
  hF.comp_continuous (f := fun z : Icc 0 s × ChartSpace => ((z.1.val,z.2) : ChartPoint))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    fun z => ⟨z.1.property,mem_univ _⟩

theorem BorelArray.len {U : ι → ChartPoint → ℝ} (hU : BorelArray s U) :
    Measurable fun z : Icc 0 s × ChartSpace => len U (z.1.val,z.2) := by
  refine Measurable.sqrt (Finset.measurable_fun_sum _ fun i _ => ?_)
  exact ((hU i).comp into_measurable).pow_const 2

theorem BorelArray.slice {U : ι → ChartPoint → ℝ} (hU : BorelArray s U) {t : ℝ}
    (ht : t ∈ Icc 0 s) : Measurable fun x : ChartSpace => Framed.len U (t,x) :=
  hU.len.comp (measurable_prodMk_left (x := (⟨t,ht⟩ : Icc 0 s)))

namespace Fields

/-- The fields contain a smooth family of positive definite metrics on `[0,s] × ℝ³`, `0 < s`. -/
structure MetricFamily (B : Fields s) : Prop where
  length : 0 < s
  smooth : ChartSmooth (slab s) B.g
  symmetric : ∀ z ∈ slab s, ∀ X Y, B.g z X Y = B.g z Y X
  positive : ∀ {z}, z ∈ slab s → ∀ v : ChartSpace, v ≠ 0 → 0 < B.g z v v

variable (B : Fields s)

/-- The norm `‖U(t)‖_z` on the leaf for the Borel leaf measure `√det g dx`. -/
def leafSize (t : ℝ) (z : ℝ≥0∞) (U : ι → ChartPoint → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => √(∑ i, U i (t,x) ^ 2)) z (B.leaf t)

theorem mixed_leafSize (h z : ℝ≥0∞) (U : ι → ChartPoint → ℝ) :
    B.mixed h z U = eLpNorm (fun t => B.leafSize t z U) h (volume.restrict (Icc 0 s)) := rfl

variable {B}

section Density

variable (H : B.MetricFamily)
include H

theorem MetricFamily.density_continuous : ContinuousOn B.density (slab s) := by
  refine ContinuousOn.sqrt ?_
  simp only [Matrix.det_apply']
  refine continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul
    (continuousOn_finsetProd _ fun i _ => ?_)
  exact ((regular H.smooth).continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const

theorem MetricFamily.density_pos {z : ChartPoint} (hz : z ∈ slab s) : 0 < B.density z := by
  have h := gram_det_positive (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (B.g z).toBilinForm
    (H.symmetric z hz) (H.positive hz)
  refine Real.sqrt_pos.mpr (h.trans_eq (congrArg Matrix.det ?_))
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  simp [axis]

private theorem MetricFamily.joint : Continuous fun z : Icc 0 s × ChartSpace =>
    B.density (z.1.val,z.2) := joint_continuous H.density_continuous

private theorem MetricFamily.joint_pos (z : Icc 0 s × ChartSpace) : 0 < B.density (z.1.val,z.2) :=
  H.density_pos ⟨z.1.property,mem_univ _⟩

/-- The slice norms of a Borel array are Borel functions of the time. -/
theorem MetricFamily.leafSize_measurable {U : ι → ChartPoint → ℝ} (hU : BorelArray s U)
    (z : ℝ≥0∞) : Measurable fun t : Icc 0 s => B.leafSize t z U :=
  TimeNorms.measurable_density (Y := Icc 0 s) H.joint.measurable H.joint_pos hU.len z

theorem MetricFamily.leafSize_aemeasurable {U : ι → ChartPoint → ℝ} (hU : BorelArray s U)
    (z : ℝ≥0∞) : AEMeasurable (fun t => B.leafSize t z U) (volume.restrict (Icc 0 s)) :=
  (aemeasurable_restrict_iff_comap_subtype measurableSet_Icc).mpr
    (H.leafSize_measurable hU z).aemeasurable

/-- For a continuous array the essential supremum over a leaf is the ordinary supremum. -/
theorem MetricFamily.leafSize_top {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContinuousOn (U i) (slab s))
    {t : ℝ} (ht : t ∈ Icc 0 s) : B.leafSize t ⊤ U = ⨆ x, ENNReal.ofReal (len U (t,x)) := by
  have hc : Continuous fun z : Icc 0 s × ChartSpace => len U (z.1.val,z.2) :=
    joint_continuous (F := len U) (continuousOn_finsetSum _ fun i _ => (hU i).pow 2).sqrt
  refine (densityNorm_top (T := Icc 0 s) H.joint H.joint_pos hc ⟨t,ht⟩).trans ?_
  exact iSup_congr fun x => Real.enorm_of_nonneg (len_nonneg U _)

/-- For a continuous array the norm on every leaf, at the two caps too, is at most the essential
supremum in time. -/
theorem MetricFamily.leafSize_le {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContinuousOn (U i) (slab s))
    {z : ℝ≥0∞} (hz : 1 ≤ z) {t : ℝ} (ht : t ∈ Icc 0 s) : B.leafSize t z U ≤ B.mixed ⊤ z U := by
  have hc : Continuous fun z : Icc 0 s × ChartSpace => len U (z.1.val,z.2) :=
    joint_continuous (F := len U) (continuousOn_finsetSum _ fun i _ => (hU i).pow 2).sqrt
  have h := (density_norms H.length H.joint H.joint_pos hc hz).2.1
  rw [mixed_leafSize,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,
    ← map_comap_subtype_coe measurableSet_Icc,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).essSup_map_measure]
  refine le_trans ?_ h.le
  exact le_iSup (densityNorm (fun z : Icc 0 s × ChartSpace => B.density (z.1.val,z.2)) z
    fun z => len U (z.1.val,z.2)) ⟨t,ht⟩

end Density

section Rules

variable {U : ι₁ → ChartPoint → ℝ} {V : ι₂ → ChartPoint → ℝ} {W : ι → ChartPoint → ℝ}
  {h h₁ h₂ z z₁ z₂ : ℝ≥0∞} {t : ℝ}

private theorem point (ht : t ∈ Icc 0 s) (x : ChartSpace) : (t,x) ∈ slab s := ⟨ht,mem_univ _⟩

/-- Monotonicity on a leaf. -/
theorem leafSize_mono (ht : t ∈ Icc 0 s) (hW : ∀ y ∈ slab s, len W y ≤ len U y) :
    B.leafSize t z W ≤ B.leafSize t z U :=
  eLpNorm_mono_real fun x => by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hW _ (point ht x)

theorem mixed_mono (hW : ∀ y ∈ slab s, len W y ≤ len U y) : B.mixed h z W ≤ B.mixed h z U :=
  TimeNorms.mono ((ae_restrict_mem measurableSet_Icc).mono fun _ ht => leafSize_mono ht hW)

/-- Hölder's inequality on a leaf. -/
theorem leafSize_product (hU : BorelArray s U) (hV : BorelArray s V) (ht : t ∈ Icc 0 s)
    (hW : ∀ y ∈ slab s, len W y ≤ len U y * len V y) (hz : z₁⁻¹ + z₂⁻¹ = z⁻¹) :
    B.leafSize t z W ≤ B.leafSize t z₁ U * B.leafSize t z₂ V :=
  Initial.RowHolder.extended hz (hU.slice ht).aestronglyMeasurable
    (hV.slice ht).aestronglyMeasurable (.of_forall fun x => by
      simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hW _ (point ht x))

/-- Hölder's inequality for the mixed norms. -/
theorem MetricFamily.mixed_product (H : B.MetricFamily) (hU : BorelArray s U) (hV : BorelArray s V)
    (hW : ∀ y ∈ slab s, len W y ≤ len U y * len V y) (hz : z₁⁻¹ + z₂⁻¹ = z⁻¹)
    (hh : h₁⁻¹ + h₂⁻¹ = h⁻¹) (h₀ : h₁ ≠ 0) (h₀' : h₂ ≠ 0) :
    B.mixed h z W ≤ B.mixed h₁ z₁ U * B.mixed h₂ z₂ V :=
  TimeNorms.holder (H.leafSize_aemeasurable hU z₁) (H.leafSize_aemeasurable hV z₂) h₀ h₀' hh
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ht => leafSize_product hU hV ht hW hz)

variable {ι' : κ → Type*} [∀ j, Fintype (ι' j)] {Q : ∀ j, ι' j → ChartPoint → ℝ}

/-- The triangle inequality on a leaf. -/
theorem leafSize_sum (hQ : ∀ j, BorelArray s (Q j)) (ht : t ∈ Icc 0 s)
    (hW : ∀ y ∈ slab s, len W y ≤ ∑ j, len (Q j) y) (hz : 1 ≤ z) :
    B.leafSize t z W ≤ ∑ j, B.leafSize t z (Q j) := by
  refine (eLpNorm_mono_real (g := ∑ j, fun x => len (Q j) (t,x)) fun x => ?_).trans
    (eLpNorm_sum_le (fun j _ => ((hQ j).slice ht).aestronglyMeasurable) hz)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Finset.sum_apply]
  exact hW _ (point ht x)

/-- The triangle inequality for the mixed norms. -/
theorem MetricFamily.mixed_sum (H : B.MetricFamily) (hQ : ∀ j, BorelArray s (Q j))
    (hW : ∀ y ∈ slab s, len W y ≤ ∑ j, len (Q j) y) (hz : 1 ≤ z) (hh : 1 ≤ h) :
    B.mixed h z W ≤ ∑ j, B.mixed h z (Q j) :=
  TimeNorms.sum_le (fun j => H.leafSize_aemeasurable (hQ j) z) hh
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ht => leafSize_sum hQ ht hW hz)

/-- The norm in `L²` of the time is at most `√s` times the essential supremum. -/
theorem mixed_two_le (z : ℝ≥0∞) (U : ι₁ → ChartPoint → ℝ) :
    B.mixed 2 z U ≤ ENNReal.ofReal √s * B.mixed ⊤ z U := by
  have h := TimeNorms.holder (ν := volume.restrict (Icc 0 s)) (F := fun _ => 1)
    (G := fun _ => B.mixed ⊤ z U) (H := fun t => B.leafSize t z U) (p := 2) (q := ⊤) (r := 2)
    aemeasurable_const aemeasurable_const two_ne_zero ENNReal.top_ne_zero (by simp) ?_
  · refine h.trans (mul_le_mul' (le_of_eq ?_) ?_)
    · rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top,Measure.restrict_apply_univ,
        Real.volume_Icc,sub_zero,enorm_eq_self,one_mul,ENNReal.toReal_ofNat]
      rcases le_or_gt 0 s with hs | hs
      · rw [Real.sqrt_eq_rpow]
        exact ENNReal.ofReal_rpow_of_nonneg hs (by norm_num)
      · rw [ENNReal.ofReal_of_nonpos hs.le,Real.sqrt_eq_zero_of_nonpos hs.le,ENNReal.ofReal_zero]
        exact ENNReal.zero_rpow_of_pos (by norm_num)
    · rw [eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
      exact essSup_le_of_ae_le _ (.of_forall fun _ => le_rfl)
  · filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict (Icc 0 s))
      fun t => B.leafSize t z U] with t ht
    rw [one_mul]
    simpa only [mixed_leafSize,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm,enorm_eq_self]
      using ht

end Rules

end Fields

end Curvature.Optical.Lapse
