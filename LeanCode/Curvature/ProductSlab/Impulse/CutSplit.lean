import Curvature.ProductSlab.Impulse.CutWindow

/-!
# Splitting cut integrals at a later time

For `st:fd161-2:correction`. The cut path at a time c is `A(c)` applied to the integral over
`[a,c)`. On a later interval `[c,d]` the cuts at the births before c are identically one and the
cuts at the births after d vanish, so an integral of cuts over `[a,b]` splits into the image of the
integral over `[a,c)` and the integral of cuts over `[c,d]`. The equation `G + KG = F` is solved by
the bounded inverse of `1 + K`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse

section Resolve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The inverse of `1 + K`. -/
def resolve (K : E →L[ℂ] E) : E →L[ℂ] E := Ring.inverse (1 + K)

theorem resolve_iff {K : E →L[ℂ] E} (h : IsUnit (1 + K)) {F G : E} :
    G + K G = F ↔ G = resolve K F := by
  have h₁ : resolve K (G + K G) = G :=
    congrArg (fun T : E →L[ℂ] E => T G) (Ring.inverse_mul_cancel _ h)
  have h₂ : resolve K F + K (resolve K F) = F :=
    congrArg (fun T : E →L[ℂ] E => T F) (Ring.mul_inverse_cancel _ h)
  constructor
  · rintro rfl
    exact h₁.symm
  · rintro rfl
    exact h₂

/-- The absorption of a term with the factor `q ≤ 1/2`. -/
theorem absorb {T B : ℝ≥0∞} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hT : T ≠ ⊤)
    (h : T ≤ B + ENNReal.ofReal q * T) : T ≤ ENNReal.ofReal (1 + 2 * q) * B := by
  by_cases hB : B = ⊤
  · rw [hB,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']
    exact le_top
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hB,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT⟩) h
  rw [ENNReal.toReal_add hB (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hq] at h₁
  have h₂ : 0 ≤ (1 + 2 * q) * (B.toReal + q * T.toReal - T.toReal) :=
    mul_nonneg (by linarith) (by linarith)
  have h₃ : 0 ≤ q * (1 - 2 * q) * T.toReal :=
    mul_nonneg (mul_nonneg hq (by linarith)) ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hT,← ENNReal.ofReal_toReal hB,← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

end Resolve

variable {a b c d : ℝ} {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {h : ℝ → X}

/-- The cut integral at the time c is the image of the integral over `[a,c)`. -/
theorem mask_prefix [CompleteSpace X] (hh : Integrable h (stripTime a b)) (hc : c ≤ b)
    [CompleteSpace E] (L : X →L[ℂ] E) :
    ∫ s, mask ℂ s c • L (h s) ∂stripTime a b = L (∫ s in Ico a c, h s) := by
  have he : (fun s => mask ℂ s c • L (h s)) = (Iic c).indicator fun s => L (h s) := by
    funext s
    by_cases hs : s ≤ c
    · rw [mask_of_le hs,one_smul,indicator_of_mem (mem_Iic.mpr hs)]
    · rw [mask_of_lt (not_le.mp hs),zero_smul,indicator_of_notMem (fun hm => hs (mem_Iic.mp hm))]
  have hi : Iic c ∩ Icc a b = Icc a c := by
    ext s
    constructor
    · exact fun hs => ⟨hs.2.1,hs.1⟩
    · exact fun hs => ⟨hs.2,hs.1,hs.2.trans hc⟩
  have hj : IntegrableOn h (Ico a c) := IntegrableOn.mono_set (t := Icc a b) hh
    (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hc))
  rw [he,integral_indicator measurableSet_Iic,stripTime,Measure.restrict_restrict measurableSet_Iic,
    hi,integral_Icc_eq_integral_Ico,L.integral_comp_comm hj]

theorem masked_early {s : ℝ} (hs : s ≤ c) (F : Lp E 2 (stripTime c d)) : masked ℂ id s F = F := by
  refine Lp.ext ?_
  filter_upwards [masked_ae (𝕜 := ℂ) measurable_id s F,ae_restrict_mem measurableSet_Icc]
    with t ht hm
  rw [ht]
  exact (congrArg (· • F t) (mask_of_le (hs.trans hm.1))).trans (one_smul ℂ _)

theorem masked_late {s : ℝ} (hs : d < s) (F : Lp E 2 (stripTime c d)) : masked ℂ id s F = 0 := by
  refine Lp.ext ?_
  filter_upwards [masked_ae (𝕜 := ℂ) measurable_id s F,ae_restrict_mem measurableSet_Icc,
    Lp.coeFn_zero E 2 (stripTime c d)] with t ht hm h₀
  rw [ht,h₀]
  exact (congrArg (· • F t) (mask_of_lt (hm.2.trans_lt hs))).trans (zero_smul ℂ _)

/-- The splitting of the births at the interval `[c,d]`. -/
theorem cuts_split [CompleteSpace X] [CompleteSpace E] (L : X →L[ℂ] Lp E 2 (stripTime c d))
    (hs : Icc c d ⊆ Icc a b) (hcd : c ≤ d) (hh : Integrable h (stripTime a b)) :
    ∫ s, masked ℂ id s (L (h s)) ∂stripTime a b =
      L (∫ s in Ico a c, h s) + ∫ s, masked ℂ id s (L (h s)) ∂stripTime c d := by
  have hc := hs (left_mem_Icc.mpr hcd)
  have hd := hs (right_mem_Icc.mpr hcd)
  have hi : IntegrableOn (fun s => masked ℂ id s (L (h s))) (Icc a b) := cuts_integrable L hh
  have h₁ : Icc a b = Ico a c ∪ (Icc c d ∪ Ioc d b) := by
    rw [Icc_union_Ioc_eq_Icc hcd hd.2,Ico_union_Icc_eq_Icc hc.1 hc.2]
  have s₁ : Ico a c ⊆ Icc a b := h₁ ▸ subset_union_left
  have s₂ : Icc c d ∪ Ioc d b ⊆ Icc a b := h₁ ▸ subset_union_right
  have s₃ : Ioc d b ⊆ Icc a b := subset_union_right.trans s₂
  have d₁ : Disjoint (Ico a c) (Icc c d ∪ Ioc d b) := by
    rw [Icc_union_Ioc_eq_Icc hcd hd.2]
    exact disjoint_left.mpr fun s h₁ h₂ => (h₁.2.trans_le h₂.1).false
  have d₂ : Disjoint (Icc c d) (Ioc d b) :=
    disjoint_left.mpr fun s h₁ h₂ => (h₂.1.trans_le h₁.2).false
  have e₁ : ∫ s in Ico a c, masked ℂ id s (L (h s)) = L (∫ s in Ico a c, h s) := by
    rw [← L.integral_comp_comm (IntegrableOn.mono_set (t := Icc a b) hh s₁)]
    exact setIntegral_congr_fun measurableSet_Ico fun s hs => masked_early hs.2.le _
  have e₂ : ∫ s in Ioc d b, masked ℂ id s (L (h s)) = 0 := by
    refine (setIntegral_congr_fun measurableSet_Ioc fun s hs => masked_late hs.1 _).trans ?_
    exact integral_zero _ _
  change ∫ s in Icc a b, masked ℂ id s (L (h s)) = _
  rw [h₁,setIntegral_union d₁ (measurableSet_Icc.union measurableSet_Ioc) (hi.mono_set s₁)
    (hi.mono_set s₂),setIntegral_union d₂ measurableSet_Ioc (hi.mono_set hs) (hi.mono_set s₃),e₁,e₂,
    add_zero]

end Curvature.ProductSlab.Impulse
