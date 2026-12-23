import Curvature.ProductSlab.Impulse.SourceWindow

/-!
# Cut integration on a time interval

For `st:fd161-2:spectral-impulses`. The path `Z(t) = ∫_Iχ_s(t)A(t)h(s)ds` of a family h on
`I = [a,b] ⊆ [0,S]` is the cut path of the extension of h by zero, restricted to I. It is continuous
and depends linearly on the class of h. The integrals `∫_Iχ_sLh(s)ds` of cut classes on I have the
same properties.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse

section Cuts

variable {a b : ℝ} {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E]
    [NormedSpace ℂ E]

theorem strip_level (t : ℝ) : stripTime a b (id ⁻¹' {t}) = 0 :=
  le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton t).le) bot_le

variable (L : X →L[ℂ] Lp E 2 (stripTime a b)) {h k l : ℝ → X} {μ : Measure ℝ}

/-- The cuts at the birth times of the images of an integrable family are integrable. -/
theorem cuts_integrable (hh : Integrable h μ) : Integrable (fun s => masked ℂ id s (L (h s))) μ :=
  (hh.norm.const_mul ‖L‖).mono' (moving_map_ae (L := fun s => (masked ℂ id s).comp L)
    (fun x => masked_continuous (by norm_num) measurable_id strip_level (L x)) measurable_id hh.1)
    (.of_forall fun s => (masked_le measurable_id s (L (h s))).trans (L.le_opNorm (h s)))

theorem cuts_norm (hh : Integrable h μ) :
    ‖∫ s, masked ℂ id s (L (h s)) ∂μ‖ ≤ ‖L‖ * ∫ s, ‖h s‖ ∂μ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hh.norm.const_mul ‖L‖) (.of_forall fun s =>
    (masked_le measurable_id s (L (h s))).trans (L.le_opNorm (h s)))

theorem cuts_add (hh : Integrable h μ) (hk : Integrable k μ) (hl : ∀ᵐ s ∂μ, l s = h s + k s) :
    ∫ s, masked ℂ id s (L (l s)) ∂μ =
      ∫ s, masked ℂ id s (L (h s)) ∂μ + ∫ s, masked ℂ id s (L (k s)) ∂μ := by
  rw [← integral_add (cuts_integrable L hh) (cuts_integrable L hk)]
  refine integral_congr_ae ?_
  filter_upwards [hl] with s hs
  rw [hs,map_add,map_add]

theorem cuts_smul (c : ℂ) (hl : ∀ᵐ s ∂μ, l s = c • h s) :
    ∫ s, masked ℂ id s (L (l s)) ∂μ = c • ∫ s, masked ℂ id s (L (h s)) ∂μ := by
  rw [← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hl] with s hs
  rw [hs,map_smul,map_smul]

end Cuts

section Paths

variable {S C : ℝ} {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (W : Window S)

/-- The inclusion of the window in the full interval. -/
def windowIn : C(Icc W.a W.b, Icc 0 S) := ⟨inclusion W.sub,continuous_inclusion W.sub⟩

/-- A family on the window, extended by zero. -/
def spread₀ (h : ℝ → X) : ℝ → X := (Icc W.a W.b).indicator h

variable {W}

omit [NormedSpace ℂ X] in
theorem spread₀_of {h : ℝ → X} {s : ℝ} (hs : s ∈ Icc W.a W.b) : spread₀ W h s = h s :=
  indicator_of_mem hs _

omit [NormedSpace ℂ X] in
theorem spread₀_integrable {h : ℝ → X} (hh : Integrable h (stripTime W.a W.b)) :
    Integrable (spread₀ W h) (stripTime 0 S) := by
  refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
  rwa [IntegrableOn,window_measure W.sub]

omit [NormedSpace ℂ X] in
theorem spread₀_integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X → Y}
    (hf : ∀ s, f s 0 = 0) (h : ℝ → X) : ∫ s, f s (spread₀ W h s) ∂stripTime 0 S =
      ∫ s, f s (h s) ∂stripTime W.a W.b := by
  have he : (fun s => f s (spread₀ W h s)) = (Icc W.a W.b).indicator fun s => f s (h s) := by
    funext s
    by_cases hs : s ∈ Icc W.a W.b
    · rw [spread₀_of hs,indicator_of_mem hs]
    · rw [spread₀,indicator_of_notMem hs,indicator_of_notMem hs,hf]
  rw [he,integral_indicator measurableSet_Icc,window_measure W.sub]

theorem window_time {t : ℝ} (hS : 0 ≤ S) (ht : t ∈ Icc W.a W.b) :
    windowIn W (projIcc W.a W.b W.lt.le t) = projIcc 0 S hS t := by
  refine Subtype.ext ?_
  change ((projIcc W.a W.b W.lt.le t : Icc W.a W.b) : ℝ) = _
  rw [projIcc_of_mem W.lt.le ht,projIcc_of_mem hS (W.sub ht)]

/-- The restriction of a full path to the window has the same values there. -/
theorem window_value {Y : Type*} [TopologicalSpace Y] (z : C(Icc 0 S, Y)) (hS : 0 ≤ S) {t : ℝ}
    (ht : t ∈ Icc W.a W.b) : (z.comp (windowIn W)) (projIcc W.a W.b W.lt.le t) =
      z (projIcc 0 S hS t) := congrArg z (window_time hS ht)

variable (W) in
/-- The path `Z(t) = ∫_Iχ_s(t)A(t)h(s)ds` on the window. -/
def cutWindow (A : Icc 0 S → X →L[ℂ] E) (h : ℝ → X) : C(Icc W.a W.b, E) :=
  (cutPath A (spread₀ W h)).comp (windowIn W)

variable {A : Icc 0 S → X →L[ℂ] E} (hA : Orbits A C) {h k l : ℝ → X}
    (hh : Integrable h (stripTime W.a W.b)) (hk : Integrable k (stripTime W.a W.b))

include hh in
theorem window_integrable (t : Icc W.a W.b) :
    Integrable (fun s => mask ℂ s t • A (windowIn W t) (h s)) (stripTime W.a W.b) := by
  refine ((A (windowIn W t)).integrable_comp hh).bdd_smul 1
    (mask_joint.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (.of_forall fun s => mask_norm _ _)

include hA hh

theorem cutWindow_apply (t : Icc W.a W.b) : cutWindow W A h t =
    ∫ s, mask ℂ s t • A (windowIn W t) (h s) ∂stripTime W.a W.b := by
  refine (cutPath_apply hA (spread₀_integrable hh) (windowIn W t)).trans ?_
  exact spread₀_integral (f := fun s x => mask ℂ s t • A (windowIn W t) x)
    (fun s => by rw [map_zero,smul_zero]) h

theorem cutWindow_norm (hS : 0 < S) :
    ‖cutWindow W A h‖ ≤ C * ∫ s, ‖h s‖ ∂stripTime W.a W.b := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (hA.nonneg hS)
    (integral_nonneg fun _ => norm_nonneg _))).mpr fun t => ?_
  refine ((cutPath A (spread₀ W h)).norm_coe_le_norm (windowIn W t)).trans ?_
  refine (cutPath_norm hA (spread₀_integrable hh) hS).trans_eq ?_
  rw [spread₀_integral (f := fun _ x => ‖x‖) fun _ => norm_zero]

/-- The path vanishes at the left end of the window. -/
theorem cutWindow_initial : cutWindow W A h ⟨W.a,left_mem_Icc.mpr W.lt.le⟩ = 0 := by
  rw [cutWindow_apply hA hh]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (strip_level (a := W.a) (b := W.b) W.a),
    ae_restrict_mem measurableSet_Icc] with s hs hm
  have h : W.a < s := lt_of_le_of_ne hm.1 (Ne.symm hs)
  rw [mask_of_lt h,zero_smul]
  rfl

theorem cutWindow_congr (hl : l =ᵐ[stripTime W.a W.b] h) : cutWindow W A l = cutWindow W A h := by
  refine ContinuousMap.ext fun t => ?_
  rw [cutWindow_apply hA (hh.congr hl.symm),cutWindow_apply hA hh]
  refine integral_congr_ae ?_
  filter_upwards [hl] with s hs
  rw [hs]

theorem cutWindow_smul (c : ℂ) (hl : ∀ᵐ s ∂stripTime W.a W.b, l s = c • h s) :
    cutWindow W A l = c • cutWindow W A h := by
  have hi : Integrable l (stripTime W.a W.b) := (hh.smul c).congr (hl.mono fun s hs => hs.symm)
  refine ContinuousMap.ext fun t => ?_
  rw [ContinuousMap.smul_apply,cutWindow_apply hA hi,cutWindow_apply hA hh,← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hl] with s hs
  rw [hs,map_smul,smul_comm]

include hk

theorem cutWindow_add (hl : ∀ᵐ s ∂stripTime W.a W.b, l s = h s + k s) :
    cutWindow W A l = cutWindow W A h + cutWindow W A k := by
  have hi : Integrable l (stripTime W.a W.b) := (hh.add hk).congr (hl.mono fun s hs => hs.symm)
  refine ContinuousMap.ext fun t => ?_
  rw [ContinuousMap.add_apply,cutWindow_apply hA hi,cutWindow_apply hA hh,cutWindow_apply hA hk,
    ← integral_add (window_integrable hh t) (window_integrable hk t)]
  refine integral_congr_ae ?_
  filter_upwards [hl] with s hs
  rw [hs,map_add,smul_add]

end Paths

end Curvature.ProductSlab.Impulse
