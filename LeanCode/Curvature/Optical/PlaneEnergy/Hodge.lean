import Curvature.Optical.PlaneEnergy.Face
import Curvature.Optical.PlaneEnergy.Hodge.Slab
import Curvature.Optical.PlaneEnergy.Hodge.TraceFree

/-!
# Section derivatives in the transported plane

Lemma `st:fd109-2:face-hodge`. The squared estimate on almost every section
is integrated in time. The curvature term uses the exponents 2, 4, 4. The
constant is chosen before the comparison constant, the height and the slab.
All norms are extended, so only the L² finiteness of the field is needed,
for the removal of the cutoff.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open Sharp (X slab)
open Sharp.Frame (basis SlabField Smooth Regular)
open Planar (Base strip)
open Tensor.WeightedContractions (tracePair)
open PlaneHodge (currentCost currentCost_pos)

variable {K s : ℝ} (H : PlaneEnergy K s) {r : ℕ}

/-- A symmetric screen tensor with zero trace for the section metric. -/
structure TraceFree (A : SlabField 0 2) : Prop where
  symm : ∀ z ∈ strip s, ∀ v w : X, bilinear (A z) v w = bilinear (A z) w v
  trace : ∀ z ∈ strip s, tracePair (H.flat z) (A z) = 0

private theorem length_nonneg (F : SlabField 0 r) (z : Base) : 0 ≤ H.length F z :=
  Real.sqrt_nonneg _

theorem bulk_sq (F : SlabField 0 r) :
    H.bulk F 2 ^ 2 = ∫⁻ z, ENNReal.ofReal (H.length F z ^ 2) ∂H.ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := H.length F) (μ := H.ν) (p := 2) two_ne_zero
  simp only [NNReal.coe_ofNat,ENNReal.rpow_ofNat,ENNReal.coe_ofNat] at h
  refine h.trans (lintegral_congr fun z => ?_)
  rw [Real.enorm_eq_ofReal (H.length_nonneg F z),ENNReal.ofReal_pow (H.length_nonneg F z)]

/-- The curvature term, with exponents 2, 4 and 4. -/
theorem curvature_holder {F : SlabField 0 r} (hF : Smooth s F) :
    ∫⁻ z, ENNReal.ofReal (|H.gauss z| * H.length F z ^ 2) ∂H.ν ≤
      eLpNorm H.gauss 2 H.ν * H.bulk F 4 ^ 2 := by
  have hk := (H.aemeasurable H.gauss_smooth.continuousOn).enorm
  have hf := (H.aemeasurable (H.length_continuous hF)).enorm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq H.ν Real.HolderConjugate.two_two hk (hf.pow_const 2)
  have h₂ := eLpNorm_nnreal_eq_lintegral (f := H.gauss) (μ := H.ν) (p := 2) two_ne_zero
  have h₄ := eLpNorm_nnreal_pow_eq_lintegral (f := H.length F) (μ := H.ν) (p := 4) four_ne_zero
  simp only [NNReal.coe_ofNat,ENNReal.coe_ofNat] at h₂ h₄
  refine (lintegral_congr fun z => ?_).trans_le (h.trans_eq ?_)
  · rw [Pi.mul_apply,ENNReal.ofReal_mul (abs_nonneg _),← Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_pow (H.length_nonneg F z),← Real.enorm_eq_ofReal (H.length_nonneg F z)]
  · rw [← h₂]
    refine congrArg (eLpNorm H.gauss 2 H.ν * ·) ?_
    have hp (z : Base) : (‖H.length F z‖ₑ ^ 2) ^ (2:ℝ) = ‖H.length F z‖ₑ ^ (4:ℝ) := by
      rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
      norm_num
    simp only [hp,← h₄]
    rw [← ENNReal.rpow_mul,← ENNReal.rpow_natCast]
    norm_num
    rfl

/-- The estimate on one section, in the notation of the slab. -/
theorem leaf_bound {F : SlabField 0 (r+1)} (hF : Smooth s F) {t : ℝ} (ht : t ∈ Icc 0 s)
    (hf : ∫⁻ x, ENNReal.ofReal (H.length F (t,x) ^ 2) ∂H.area t < ⊤) :
    ∫⁻ x, ENNReal.ofReal (H.length (H.gradient F) (t,x) ^ 2) ∂H.area t ≤
      ∫⁻ x, ENNReal.ofReal (H.length (H.ext F) (t,x) ^ 2 + 2 * H.length (H.div F) (t,x) ^ 2 +
        currentCost r * (|H.gauss (t,x)| * H.length F (t,x) ^ 2)) ∂H.area t := by
  have h := PlaneHodge.leaf (H.P t) (hF.slice ht) hf
  unfold PlaneHodge.density at h
  exact h

/-- The squared estimate for covariant fields of any positive rank. -/
theorem squared {F : SlabField 0 (r+1)} (hF : Smooth s F) (h₂ : H.bulk F 2 < ⊤) :
    H.bulk (H.gradient F) 2 ^ 2 ≤ 2 * (H.bulk (H.ext F) 2 ^ 2 + 2 * H.bulk (H.div F) 2 ^ 2 +
      ENNReal.ofReal (currentCost r) * (eLpNorm H.gauss 2 H.ν * H.bulk F 4 ^ 2)) := by
  have hc := (currentCost_pos r).le
  let a := fun z => H.length (H.gradient F) z ^ 2
  let u := fun z => H.length (H.ext F) z ^ 2
  let v := fun z => 2 * H.length (H.div F) z ^ 2
  let w := fun z => currentCost r * (|H.gauss z| * H.length F z ^ 2)
  let m := fun z => H.length F z ^ 2
  have ha : ContinuousOn a (strip s) := (H.length_continuous (H.gradient_smooth hF)).pow 2
  have hu : ContinuousOn u (strip s) := (H.length_continuous (H.ext_smooth hF)).pow 2
  have hv : ContinuousOn v (strip s) :=
    continuousOn_const.mul ((H.length_continuous (H.div_smooth hF)).pow 2)
  have hm : ContinuousOn m (strip s) := (H.length_continuous hF).pow 2
  have hw : ContinuousOn w (strip s) :=
    continuousOn_const.mul (H.gauss_smooth.continuousOn.abs.mul hm)
  have hsum : ContinuousOn (fun z => u z + v z + w z) (strip s) := (hu.add hv).add hw
  have hu₀ (z) : 0 ≤ u z := sq_nonneg _
  have hv₀ (z) : 0 ≤ v z := by positivity
  have hw₀ (z) : 0 ≤ w z := mul_nonneg hc (mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have h₂' : ∫⁻ t in Icc 0 s, ∫⁻ x, ENNReal.ofReal (m (t,x)) ∂H.area t < ⊤ := by
    rw [← (H.slab_integral hm).1]
    refine (lintegral_mono' H.μ_le le_rfl).trans_lt ?_
    rw [lintegral_smul_measure,← H.bulk_sq,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.pow_lt_top h₂)
  have hl : ∫⁻ z, ENNReal.ofReal (a z) ∂H.μ ≤ ∫⁻ z, ENNReal.ofReal (u z + v z + w z) ∂H.μ := by
    rw [(H.slab_integral ha).1,(H.slab_integral hsum).1]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_lt_top' (H.slab_integral hm).2 h₂'.ne] with t ht hfin
    exact H.leaf_bound hF ht hfin
  have hs : ∫⁻ z, ENNReal.ofReal (u z + v z + w z) ∂H.ν = H.bulk (H.ext F) 2 ^ 2 +
      2 * H.bulk (H.div F) 2 ^ 2 + ENNReal.ofReal (currentCost r) *
        ∫⁻ z, ENNReal.ofReal (|H.gauss z| * H.length F z ^ 2) ∂H.ν := by
    have hq (z) : ENNReal.ofReal (u z + v z + w z) =
        ENNReal.ofReal (u z) + 2 * ENNReal.ofReal (H.length (H.div F) z ^ 2) +
          ENNReal.ofReal (currentCost r) * ENNReal.ofReal (|H.gauss z| * H.length F z ^ 2) := by
      rw [ENNReal.ofReal_add (add_nonneg (hu₀ z) (hv₀ z)) (hw₀ z),
        ENNReal.ofReal_add (hu₀ z) (hv₀ z),ENNReal.ofReal_mul hc,ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat]
    have hd : AEMeasurable (fun z => ENNReal.ofReal (H.length (H.div F) z ^ 2)) H.ν :=
      (H.aemeasurable ((H.length_continuous (H.div_smooth hF)).pow 2)).ennreal_ofReal
    have hk : AEMeasurable (fun z => ENNReal.ofReal (|H.gauss z| * H.length F z ^ 2)) H.ν :=
      (H.aemeasurable (H.gauss_smooth.continuousOn.abs.mul hm)).ennreal_ofReal
    rw [lintegral_congr hq,lintegral_add_right' _ (hk.const_mul _),
      lintegral_add_right' _ (hd.const_mul _),lintegral_const_mul'' _ hk,
      lintegral_const_mul'' _ hd,H.bulk_sq,H.bulk_sq]
  calc
    H.bulk (H.gradient F) 2 ^ 2 = ∫⁻ z, ENNReal.ofReal (a z) ∂H.ν := H.bulk_sq _
    _ ≤ ∫⁻ z, ENNReal.ofReal (a z) ∂H.μ := lintegral_mono' H.ν_le le_rfl
    _ ≤ ∫⁻ z, ENNReal.ofReal (u z + v z + w z) ∂((2:ℝ≥0∞) • H.ν) :=
      hl.trans (lintegral_mono' H.μ_le le_rfl)
    _ ≤ _ := by
      rw [lintegral_smul_measure,smul_eq_mul,hs]
      gcongr
      exact H.curvature_holder hF

/-- The bounded ranks of the lemma use this one absolute constant. -/
def faceCost : ℝ := √(8 + 2 * currentCost 1)

theorem faceCost_pos : 0 < faceCost := by
  have := currentCost_pos 1
  exact Real.sqrt_pos.mpr (by positivity)

private theorem root {N a b k f : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : N ^ 2 ≤ ENNReal.ofReal c * (a ^ 2 + b ^ 2 + k * f ^ 2)) :
    N ≤ ENNReal.ofReal (√c) * (a + b + k ^ (1/2:ℝ) * f) := by
  have hk : (k ^ (1/2:ℝ)) ^ 2 = k := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have hs : a ^ 2 + b ^ 2 + k * f ^ 2 ≤ (a + b + k ^ (1/2:ℝ) * f) ^ 2 := by
    conv_lhs => rw [← hk,← mul_pow]
    have he (x y : ℝ≥0∞) : x ^ 2 + y ^ 2 ≤ (x+y) ^ 2 := by
      rw [add_sq]
      gcongr
      exact le_self_add
    exact (add_le_add_left (he a b) _).trans (he _ _)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp (h.trans ?_)
  rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt hc]
  exact mul_le_mul_right hs _

/-- For a symmetric trace-free tensor the two bulk norms are proportional. -/
theorem ext_traceFree {A : SlabField 0 2} (hA : Smooth s A) (h : H.TraceFree A) :
    H.bulk (H.ext A) 2 ^ 2 = 2 * H.bulk (H.div A) 2 ^ 2 := by
  rw [H.bulk_sq,H.bulk_sq,← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  have hm : ∀ᵐ z ∂H.ν, z ∈ strip s := H.ν_ac.ae_le (ae_restrict_mem (strip_measurable s))
  refine lintegral_congr_ae (hm.mono fun z hz => ?_)
  have he : H.length (H.ext A) z ^ 2 = 2 * H.length (H.div A) z ^ 2 :=
    PlaneHodge.leaf_traceFree (H.P z.1) (hA.slice hz.1) (fun x => h.symm (z.1,x) ⟨hz.1,mem_univ _⟩)
      (fun x => h.trace (z.1,x) ⟨hz.1,mem_univ _⟩) z.2
  dsimp only
  rw [he,ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]

/-- **Lemma `st:fd109-2:face-hodge`.** The two estimates hold separately, with
one absolute constant. -/
theorem face_hodge :
    ∃ C : ℝ, 0 < C ∧ ∀ {K s : ℝ} (H : PlaneEnergy K s),
      (∀ {w : SlabField 0 1}, Smooth s w → H.bulk w 2 < ⊤ →
        H.bulk (H.gradient w) 2 ≤ ENNReal.ofReal C * (H.bulk (H.div w) 2 + H.bulk (H.ext w) 2 +
          eLpNorm H.gauss 2 H.ν ^ (1/2:ℝ) * H.bulk w 4)) ∧
      ∀ {A : SlabField 0 2}, Smooth s A → H.TraceFree A → H.bulk A 2 < ⊤ →
        H.bulk (H.gradient A) 2 ≤ ENNReal.ofReal C * (H.bulk (H.div A) 2 +
          eLpNorm H.gauss 2 H.ν ^ (1/2:ℝ) * H.bulk A 4) := by
  have h₀ : 0 ≤ 8 + 2 * currentCost 1 := by have := currentCost_pos 1; positivity
  have h₂ : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have hc₀ : currentCost 0 = 8 := by norm_num [currentCost]
  have hc₁ : currentCost 1 = 32 := by norm_num [currentCost]
  have hc {x : ℝ} (hx : x ≤ 8 + 2 * currentCost 1) (y : ℝ≥0∞) :
      ENNReal.ofReal x * y ≤ ENNReal.ofReal (8 + 2 * currentCost 1) * y :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal hx) y
  refine ⟨faceCost,faceCost_pos,fun {K s} H => ⟨fun {w} hw hl => root h₀ ?_,
    fun {A} hA hT hl => ?_⟩⟩
  · refine (H.squared hw hl).trans ?_
    calc
      _ = ENNReal.ofReal 4 * H.bulk (H.div w) 2 ^ 2 + ENNReal.ofReal 2 * H.bulk (H.ext w) 2 ^ 2 +
          ENNReal.ofReal (2 * currentCost 0) * (eLpNorm H.gauss 2 H.ν * H.bulk w 4 ^ 2) := by
        rw [show (4:ℝ) = 2 * 2 by norm_num,ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul zero_le_two,← h₂]
        ring
      _ ≤ _ := by
        rw [mul_add,mul_add]
        refine add_le_add (add_le_add (hc ?_ _) (hc ?_ _)) (hc ?_ _) <;>
          norm_num [hc₀,hc₁]
  · have h := root (N := H.bulk (H.gradient A) 2) (a := H.bulk (H.div A) 2) (b := 0)
      (k := eLpNorm H.gauss 2 H.ν) (f := H.bulk A 4) h₀ ?_
    · simpa only [add_zero,faceCost] using h
    · refine (H.squared hA hl).trans ?_
      rw [H.ext_traceFree hA hT]
      calc
        _ = ENNReal.ofReal 8 * H.bulk (H.div A) 2 ^ 2 +
            ENNReal.ofReal (2 * currentCost 1) * (eLpNorm H.gauss 2 H.ν * H.bulk A 4 ^ 2) := by
          rw [show (8:ℝ) = 2 * (2 * 2) by norm_num,ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_mul zero_le_two,← h₂]
          ring
        _ ≤ _ := by
          rw [mul_add,zero_pow two_ne_zero,add_zero]
          refine add_le_add (hc ?_ _) (hc ?_ _) <;> norm_num [hc₁]

end Curvature.Optical.PlaneEnergy
