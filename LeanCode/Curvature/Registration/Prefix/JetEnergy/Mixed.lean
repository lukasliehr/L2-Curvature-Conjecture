import Curvature.Registration.Prefix.JetEnergy.Derivative
import Curvature.SpatialCap.MeasurableCuts

/-!
# Mixed norms of majorants on the registered cuts

For `jet:energy`, first work in L² of Lebesgue time and L²
on the restricted leaves. The lower lapse bound transfers the
spacetime sources once. A single time Cauchy–Schwarz step supplies
the square root of the actual interval length.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Regional.Background (scalar_holder)
open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

def mixedLp (p : ℝ≥0∞) (f : I.cap.R.M → ℝ) :=
  eLpNorm (I.sliceLp p f) 2 (volume.restrict I.cut.J)

theorem slice_measurable {f : I.cap.R.M → ℝ} (hf : Continuous f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : Measurable (I.sliceLp p f) := by
  let R := Family.region I.cap.B I.G I.size
  let B := I.G.capParameters I.size
  have hh : ContinuousOn (f ∘ I.cap.R.Y) B.K :=
    hf.comp_continuousOn (I.cap.R.Y_continuous.mono B.subset)
  have he := (R.measurable_cuts hh.restrict.measurable hp).2.2.1
  have hx : R.Ω = I.cut.Ω := (Family.region_eq I.cap.B I.G I.size).trans I.region_eq.symm
  unfold SpatialCap.Region.cut at he
  rw [hx] at he
  unfold sliceLp
  simp_rw [I.slice_eq]
  exact he

theorem mixed_square (p : ℝ≥0∞) (f : I.cap.R.M → ℝ) :
    I.mixedLp p f ^ 2 = ∫⁻ t in I.cut.J, I.sliceLp p f t ^ 2 := by
  rw [mixedLp,eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]
  simp only [enorm_eq_self,ENNReal.rpow_two]

theorem time_volume : volume I.cut.J = ENNReal.ofReal (F.ℓ W.d) := by
  rw [I.interval_eq,Real.volume_Icc,sub_neg_eq_add,zero_add]

theorem time_one : volume I.cut.J ≤ 1 := by
  rw [I.time_volume,ENNReal.ofReal_le_one]
  exact I.G.length.2.trans (by norm_num)

theorem mixed_domination {f g : I.cap.R.M → ℝ} {p q : ℝ≥0∞} {B : ℝ≥0∞} (hB : B < ⊤)
    (h : ∀ t ∈ I.cut.J, I.sliceLp p f t ≤ B * I.sliceLp q g t) :
    I.mixedLp p f ≤ B * I.mixedLp q g := by
  apply Regional.le_of_square
  rw [I.mixed_square,mul_pow,I.mixed_square,← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [← mul_pow]
  exact pow_le_pow_left₀ zero_le (h t ht) _

structure Mixed (f : I.cap.R.M → ℝ) (B : ℝ≥0∞) : Prop where
  cont : Continuous f
  norm : I.mixedLp 2 f ≤ B

namespace Mixed

variable {I} {f g : I.cap.R.M → ℝ} {B C : ℝ≥0∞}

theorem add (hf : I.Mixed f B) (hg : I.Mixed g C) : I.Mixed (fun x => f x + g x) (B+C) := by
  refine ⟨hf.cont.add hg.cont,?_⟩
  have hm := I.slice_measurable hf.cont (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hn := I.slice_measurable hg.cont (by norm_num : (1:ℝ≥0∞) ≤ 2)
  refine le_trans (b := eLpNorm (I.sliceLp 2 f + I.sliceLp 2 g) 2 (volume.restrict I.cut.J))
    (eLpNorm_mono_enorm_ae ?_) ((eLpNorm_add_le hm.aestronglyMeasurable hn.aestronglyMeasurable
      (by norm_num)).trans (add_le_add hf.norm hg.norm))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [enorm_eq_self,enorm_eq_self,Pi.add_apply]
  exact eLpNorm_add_le (I.slice_cont hf.cont ht).aestronglyMeasurable
    (I.slice_cont hg.cont ht).aestronglyMeasurable (by norm_num)

theorem scale (hf : I.Mixed f B) {r : ℝ} (hr : 0 ≤ r) :
    I.Mixed (fun x => r * f x) (ENNReal.ofReal r * B) := by
  refine ⟨continuous_const.mul hf.cont,le_trans
    (I.mixed_domination (g := f) (q := 2) ENNReal.ofReal_lt_top ?_) (mul_le_mul_right hf.norm _)⟩
  intro t _
  exact (eLpNorm_const_smul r (I.onSlice f t) 2 (I.cut.sliceMeasure t)).trans_le
    (by rw [Real.enorm_of_nonneg hr]; exact le_rfl)

theorem mono (hf : I.Mixed f B) (h : B ≤ C) : I.Mixed f C := ⟨hf.cont,hf.norm.trans h⟩

theorem uniform (hf : Continuous f) (h : ∀ t ∈ I.cut.J, I.sliceLp 2 f t ≤ B) :
    I.Mixed f B := by
  refine ⟨hf,Regional.le_of_square ?_⟩
  rw [I.mixed_square]
  refine le_trans (b := ∫⁻ _ in I.cut.J, B^2) (lintegral_mono_ae ?_) ?_
  · exact (ae_restrict_mem measurableSet_Icc).mono fun _ ht => pow_le_pow_left₀ zero_le (h _ ht) _
  · rw [setLIntegral_const]
    exact mul_le_of_le_one_right' I.time_one

theorem product (hf : Continuous f) (hg : Continuous g) {p q : ℝ≥0∞}
    [ENNReal.HolderTriple p q 2] (hB : B < ⊤)
    (hu : ∀ t ∈ I.cut.J, I.sliceLp q g t ≤ B) (hm : I.mixedLp p f ≤ C) :
    I.Mixed (fun x => f x * g x) (B*C) := by
  refine ⟨hf.mul hg,le_trans (I.mixed_domination (g := f) (q := p) hB ?_)
    (mul_le_mul_right hm _)⟩
  intro t ht
  rw [mul_comm]
  exact (scalar_holder (p := p) (q := q) (I.slice_cont hf ht).aestronglyMeasurable
    (I.slice_cont hg ht).aestronglyMeasurable).trans (mul_le_mul_right (hu _ ht) _)

theorem bulk (hf : Continuous f) (h : eLpNorm f 2 (I.cap.R.dV.restrict I.D) ≤ B) :
    I.Mixed f (2*B) := by
  refine ⟨hf,Regional.le_of_square ?_⟩
  rw [I.mixed_square,mul_pow]
  refine le_trans (b := 2^2 * eLpNorm f 2 (I.cap.R.dV.restrict I.D)^2) ?_
    (mul_le_mul_right (pow_le_pow_left₀ zero_le h _) _)
  rw [I.bulk_eLpNorm,Regional.two_square]
  have he := I.chart_integral (hf.measurable.enorm.pow_const 2)
  rw [Function.comp_def,he,← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono' (Measure.restrict_mono_set _ I.time_sub) fun t => ?_
  rw [sliceLp,Regional.two_square,← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun x => ?_
  have hn := ENNReal.ofReal_le_ofReal (I.cap.B.bounds.lapse (I.cap.R.Y (t,x)))
  have hb : (1:ℝ≥0∞) ≤ 2^2 * ENNReal.ofReal (I.cut.n (t,x)) := by
    refine le_trans ?_ (mul_le_mul_right hn (2^2:ℝ≥0∞))
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity),ENNReal.one_le_ofReal]
    norm_num
  rw [mul_left_comm]
  exact le_mul_of_one_le_right' hb

theorem to_source {ι : Type*} [Fintype ι] (z : ι → I.cap.R.M → ℝ)
    (hf : I.Mixed f B) (h : ∀ x, ScalarRegion.arrayLength (fun i => I.cap.R.C.box (z i) x) ≤ f x) :
    I.sourceNorm z ≤ ENNReal.ofReal (√(F.ℓ W.d)) * B := by
  have hm := I.slice_measurable hf.cont (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hl := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (hm.aestronglyMeasurable (μ := volume.restrict I.cut.J))
  rw [Measure.restrict_apply_univ,I.time_volume,ENNReal.toReal_one,ENNReal.toReal_ofNat,
    show (1:ℝ)/1 - 1/2 = 1/2 by norm_num,ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ F.ℓ W.d from I.G.length.1.le)
      (by norm_num),← Real.sqrt_eq_rpow,mul_comm] at hl
  refine le_trans ?_ (hl.trans (mul_le_mul_right hf.norm _))
  apply eLpNorm_mono_enorm
  intro t
  rw [enorm_eq_self,Real.enorm_of_nonneg ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_toReal_le.trans (eLpNorm_mono_real fun x => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact h _

end Mixed
end Curvature.Registration.Family.Base
