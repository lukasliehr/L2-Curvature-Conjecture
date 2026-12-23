import Curvature.ProductSlab.Completed.Forcing
import Curvature.ProductSlab.Impulse.Restriction

/-!
# Sources on a smaller time interval

For `st:fd161-2:spectral-impulses`. Restriction of `L²` classes in time to a smaller interval is
contractive, extension by zero is isometric, and restriction undoes the extension. Both maps are
compatible with the cuts `χ_s` and with the geometric norm `‖dF‖_{L²(dV;I)}`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open Restart.Completed (HomOne)

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {a b c d e f : ℝ}
    (hs : Icc c d ⊆ Icc a b)

include hs in
theorem window_measure : (stripTime a b).restrict (Icc c d) = stripTime c d := by
  rw [Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr hs]

include hs in
theorem window_le : stripTime c d ≤ ENNReal.ofReal 1 • stripTime a b := by
  rw [ENNReal.ofReal_one,one_smul]
  exact Measure.restrict_mono hs le_rfl

/-- Restriction of a class to a smaller time interval. -/
def shrink : Lp E 2 (stripTime a b) →L[ℂ] Lp E 2 (stripTime c d) :=
  changeL (window_le hs) zero_le_one

theorem shrink_ae (F : Lp E 2 (stripTime a b)) : shrink hs F =ᵐ[stripTime c d] F :=
  changeL_ae _ _ F

theorem shrink_le (F : Lp E 2 (stripTime a b)) : ‖shrink hs F‖ ≤ ‖F‖ := by
  have h := change_bound (window_le hs) zero_le_one F
  rwa [Real.sqrt_one,one_mul] at h

theorem shrink_shrink (hs' : Icc e f ⊆ Icc c d) (F : Lp E 2 (stripTime a b)) :
    shrink hs' (shrink hs F) = shrink (hs'.trans hs) F := by
  refine Lp.ext ?_
  have h := Measure.restrict_mono hs' (le_refl (volume : Measure ℝ))
  filter_upwards [shrink_ae hs' (shrink hs F),shrink_ae (hs'.trans hs) F,
    ae_mono h (shrink_ae hs F)] with t h₁ h₂ h₃
  rw [h₁,h₂,h₃]

omit [NormedSpace ℂ E] in
include hs in
theorem extend_mem (F : Lp E 2 (stripTime c d)) :
    MemLp ((Icc c d).indicator F) 2 (stripTime a b) :=
  (memLp_indicator_iff_restrict measurableSet_Icc).mpr (by
    rw [window_measure hs]
    exact Lp.memLp F)

omit [NormedSpace ℂ E] in
include hs in
/-- Statements which hold almost everywhere on the smaller interval. -/
theorem ae_window_mem {P : ℝ → Prop} (h : ∀ᵐ t ∂stripTime c d, P t) :
    ∀ᵐ t ∂stripTime a b, t ∈ Icc c d → P t :=
  (ae_restrict_iff' measurableSet_Icc).mp (by rwa [window_measure hs])

/-- Extension of a class by zero to a larger time interval. -/
def extend : Lp E 2 (stripTime c d) →ₗᵢ[ℂ] Lp E 2 (stripTime a b) where
  toFun F := (extend_mem hs F).toLp _
  map_add' F G := Lp.ext (by
    filter_upwards [(extend_mem hs (F + G)).coeFn_toLp,(extend_mem hs F).coeFn_toLp,
      (extend_mem hs G).coeFn_toLp,Lp.coeFn_add ((extend_mem hs F).toLp _)
        ((extend_mem hs G).toLp _),ae_window_mem hs (Lp.coeFn_add F G)] with t h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]
    by_cases ht : t ∈ Icc c d
    · simp only [indicator_of_mem ht]
      exact h₅ ht
    · simp only [indicator_of_notMem ht,add_zero])
  map_smul' k F := Lp.ext (by
    filter_upwards [(extend_mem hs (k • F)).coeFn_toLp,(extend_mem hs F).coeFn_toLp,
      Lp.coeFn_smul k ((extend_mem hs F).toLp _),ae_window_mem hs (Lp.coeFn_smul k F)]
      with t h₁ h₂ h₃ h₄
    rw [RingHom.id_apply,h₁,h₃,Pi.smul_apply,h₂]
    by_cases ht : t ∈ Icc c d
    · simp only [indicator_of_mem ht]
      exact h₄ ht
    · simp only [indicator_of_notMem ht,smul_zero])
  norm_map' F := by
    change ‖(extend_mem hs F).toLp _‖ = ‖F‖
    rw [Lp.norm_toLp,Lp.norm_def,eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc,
      window_measure hs]

theorem extend_ae (F : Lp E 2 (stripTime c d)) :
    extend hs F =ᵐ[stripTime a b] (Icc c d).indicator F := (extend_mem hs F).coeFn_toLp

theorem shrink_extend (F : Lp E 2 (stripTime c d)) : shrink hs (extend hs F) = F := by
  refine Lp.ext ?_
  have h := Measure.restrict_mono hs (le_refl (volume : Measure ℝ))
  filter_upwards [shrink_ae hs (extend hs F),ae_mono h (extend_ae hs F),
    ae_restrict_mem measurableSet_Icc] with t h₁ h₂ h₃
  rw [h₁,h₂,indicator_of_mem h₃]

/-- Cuts commute with restriction. -/
theorem shrink_masked (s : ℝ) (F : Lp E 2 (stripTime a b)) :
    shrink hs (masked ℂ id s F) = masked ℂ id s (shrink hs F) := by
  refine Lp.ext ?_
  have h := Measure.restrict_mono hs (le_refl (volume : Measure ℝ))
  filter_upwards [shrink_ae hs (masked ℂ id s F),ae_mono h (masked_ae (𝕜 := ℂ) measurable_id s F),
    masked_ae (𝕜 := ℂ) measurable_id s (shrink hs F),shrink_ae hs F] with t h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]

end Maps

section Geometric

variable {S : ℝ} (D : Framed S) {V W : Window S}

theorem homSlice_zero (t : ℝ) : D.homSlice t 0 = 0 := by
  rw [Framed.homSlice]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have h₀ : (0 : HomOne).gradient = 0 :=
    (Restart.Completed.gradientL_apply 0).symm.trans (map_zero Restart.Completed.gradientL)
  have h : ((0 : HomOne).gradient : Space → Sobolev.Gradient 3 ℂ) =ᵐ[volume] 0 := by
    rw [h₀]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [Restart.Completed.leafVolume_ac.ae_le h] with x hx
  have hl : Restart.Completed.length (D.leaf t x) (0 : Space →L[ℝ] ℂ) = 0 := by
    simp [Restart.Completed.length,Restart.Completed.pair]
  rw [hx,Pi.zero_apply,map_zero,hl,enorm_zero]
  simp

theorem homNorm_congr {F F' : ℝ → HomOne} (h : F =ᵐ[stripTime W.a W.b] F') :
    D.homNorm W F = D.homNorm W F' := by
  refine Framed.sq_inj ?_
  rw [Framed.homNorm_sq,Framed.homNorm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with t ht
  rw [ht]

/-- The norm `‖dF‖_{L²(dV)}` of the extension by zero is the one on the interval. -/
theorem homNorm_extend (h : Icc V.a V.b ⊆ Icc W.a W.b) (F : HomForcing V.a V.b) :
    D.homNorm W (extend h F) = D.homNorm V F := by
  refine (homNorm_congr D (extend_ae h F)).trans (Framed.sq_inj ?_)
  rw [Framed.homNorm_sq,Framed.homNorm_sq]
  have he : (fun t => D.homSlice t ((Icc V.a V.b).indicator F t)) =
      (Icc V.a V.b).indicator fun t => D.homSlice t (F t) := by
    funext t
    by_cases ht : t ∈ Icc V.a V.b
    · rw [indicator_of_mem ht,indicator_of_mem ht]
    · rw [indicator_of_notMem ht,indicator_of_notMem ht,homSlice_zero]
  rw [he,lintegral_indicator measurableSet_Icc,window_measure h]

/-- Restriction decreases the norm `‖dF‖_{L²(dV)}`. -/
theorem homNorm_shrink (h : Icc V.a V.b ⊆ Icc W.a W.b) (F : HomForcing W.a W.b) :
    D.homNorm V (shrink h F) ≤ D.homNorm W F := by
  rw [homNorm_congr D (shrink_ae h F)]
  refine (ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp ?_
  rw [Framed.homNorm_sq,Framed.homNorm_sq]
  exact lintegral_mono_set h

end Geometric

end Curvature.ProductSlab.Impulse
