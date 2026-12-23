import Curvature.Optical.Estimates.RayRepresentatives
import Curvature.Sharp.Setting.Mixed
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Mixed norms under a fixed planar change of labels

Lemma `st:fd109-6:chart-norms`. The time norm on a ray is the library
seminorm for Lebesgue measure on `[0,s]`. At `s=0` it vanishes for finite
exponents and is the cap magnitude for the exponent infinity. It is a
Borel function of the label and commutes with a time-independent change
of labels. The image measure of a planar diffeomorphism with
`D⁻¹ ≤ |det dΦ| ≤ D` lies between `D⁻¹` and `D` times Lebesgue measure,
which gives the factors `D^(1/p)` for all exponents at once.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.FixedFace.Traces.Labels

open Sharp (X time)

/-- The extended time norm on one ray over `[0,s]`, with cap evaluation at
`s=0` for the exponent infinity. -/
def rayTime (s : ℝ) (q : ℝ≥0∞) (f : ℝ → ℝ) : ℝ≥0∞ :=
  if s = 0 ∧ q = ⊤ then ‖f 0‖ₑ else eLpNorm f q (volume.restrict (Icc 0 s))

/-- The extended mixed norm, first in time and then in the planar label. -/
def mixed (s : ℝ) (p q : ℝ≥0∞) (F : ℝ × X → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun y => rayTime s q fun t => F (t,y)) p volume

variable {s D : ℝ} {p q : ℝ≥0∞} {F : ℝ × X → ℝ}

theorem rayTime_eq (h : s ≠ 0 ∨ q ≠ ⊤) (f : ℝ → ℝ) :
    rayTime s q f = eLpNorm f q (volume.restrict (Icc 0 s)) :=
  if_neg fun hh => h.elim (· hh.1) (· hh.2)

theorem rayTime_cap (f : ℝ → ℝ) : rayTime 0 ⊤ f = ‖f 0‖ₑ := if_pos ⟨rfl,rfl⟩

theorem rayTime_zero (hq : q ≠ ⊤) (f : ℝ → ℝ) : rayTime 0 q f = 0 := by
  rw [rayTime_eq (.inr hq),Icc_self,Measure.restrict_singleton,Real.volume_singleton,zero_smul,
    eLpNorm_measure_zero]

/-- Outside the cap convention this is the mixed norm of the slab. -/
theorem mixed_eq (h : s ≠ 0 ∨ q ≠ ⊤) (p : ℝ≥0∞) (F : ℝ × X → ℝ) :
    mixed s p q F = Sharp.xt s p q F := by
  simp only [mixed,rayTime_eq h]
  rfl

/-- For a continuous profile the supremum norm in time is the pointwise
supremum over the closed interval, also at length zero. -/
theorem rayTime_sup (hs : 0 ≤ s) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 s)) :
    rayTime s ⊤ f = ⨆ t ∈ Icc 0 s, ‖f t‖ₑ := by
  obtain rfl | h := hs.eq_or_lt
  · rw [rayTime_cap,Icc_self]
    simp only [mem_singleton_iff,iSup_iSup_eq_left]
  · rw [rayTime_eq (.inl h.ne'),RayRepresentatives.time_length h hf]

theorem measurable_rayTime (hs : 0 ≤ s)
    (hF : Measurable fun z : Icc (0:ℝ) s × X => F (z.1,z.2)) (q : ℝ≥0∞) :
    Measurable fun y => rayTime s q fun t => F (t,y) := by
  by_cases h : s = 0 ∧ q = ⊤
  · simp only [rayTime,if_pos h]
    exact (hF.comp (measurable_const.prodMk measurable_id :
      Measurable fun y : X => ((⟨0,left_mem_Icc.mpr hs⟩ : Icc (0:ℝ) s),y))).enorm
  simp only [rayTime,if_neg h]
  have hG : Measurable ((Icc 0 s ×ˢ univ).indicator F) := by
    refine measurable_of_restrict_of_restrict_compl (s := Icc 0 s ×ˢ univ)
      (measurableSet_Icc.prod .univ) ?_ ?_
    · have hm : Measurable fun z : ↥(Icc 0 s ×ˢ (univ : Set X)) =>
          ((⟨z.1.1,z.2.1⟩ : Icc 0 s),z.1.2) :=
        (measurable_subtype_coe.fst.subtype_mk).prodMk measurable_subtype_coe.snd
      have he : (Icc 0 s ×ˢ (univ : Set X)).restrict ((Icc 0 s ×ˢ univ).indicator F) =
          (fun z : Icc (0:ℝ) s × X => F (z.1,z.2)) ∘ fun z => ((⟨z.1.1,z.2.1⟩ : Icc 0 s),z.1.2) :=
        funext fun z => indicator_of_mem z.2 F
      rw [he]
      exact hF.comp hm
    · have he : (Icc 0 s ×ˢ (univ : Set X))ᶜ.restrict ((Icc 0 s ×ˢ univ).indicator F) =
          fun _ => 0 := funext fun z => indicator_of_notMem z.2 F
      rw [he]
      exact measurable_const
  have he (y : X) : eLpNorm (fun t => F (t,y)) q (volume.restrict (Icc 0 s)) =
      eLpNorm (fun t => (Icc 0 s ×ˢ univ).indicator F (t,y)) q (volume.restrict (Icc 0 s)) :=
    eLpNorm_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [indicator_of_mem (show (t,y) ∈ Icc 0 s ×ˢ univ from ⟨ht,mem_univ _⟩)])
  simp only [he]
  exact Sharp.measurable_xt s hG.stronglyMeasurable q

section Measure

variable {Φ : X ≃ X}

theorem volume_image (hΦ : ContDiff ℝ 1 Φ) {A : Set X} (hA : MeasurableSet A) :
    volume A = ∫⁻ y in Φ ⁻¹' A, ENNReal.ofReal |(fderiv ℝ Φ y).det| := by
  rw [lintegral_abs_det_fderiv_eq_addHaar_image volume (hΦ.continuous.measurable hA)
    (fun y _ => (hΦ.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
    Φ.injective.injOn,image_preimage_eq _ Φ.surjective]

theorem volume_le (hΦ : ContDiff ℝ 1 Φ) (hu : ∀ y, |(fderiv ℝ Φ y).det| ≤ D) :
    volume ≤ ENNReal.ofReal D • Measure.map Φ (volume : Measure X) := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.smul_apply,Measure.map_apply hΦ.continuous.measurable hA,volume_image hΦ hA,
    smul_eq_mul,← setLIntegral_const]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hu y)

theorem map_le (hD : 0 < D) (hΦ : ContDiff ℝ 1 Φ) (hl : ∀ y, D⁻¹ ≤ |(fderiv ℝ Φ y).det|) :
    Measure.map Φ (volume : Measure X) ≤ ENNReal.ofReal D • volume := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.smul_apply,Measure.map_apply hΦ.continuous.measurable hA,volume_image hΦ hA,
    smul_eq_mul]
  have h : ENNReal.ofReal D⁻¹ * volume (Φ ⁻¹' A) ≤
      ∫⁻ y in Φ ⁻¹' A, ENNReal.ofReal |(fderiv ℝ Φ y).det| := by
    rw [← setLIntegral_const]
    exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hl y)
  calc volume (Φ ⁻¹' A) = ENNReal.ofReal D * (ENNReal.ofReal D⁻¹ * volume (Φ ⁻¹' A)) := by
        rw [← mul_assoc,← ENNReal.ofReal_mul hD.le,mul_inv_cancel₀ hD.ne',ENNReal.ofReal_one,
          one_mul]
    _ ≤ _ := mul_le_mul_right h _

/-- The two substitution bounds for a Borel size of the label. -/
theorem comp_bounds (hD : 0 < D) (hΦ : ContDiff ℝ 1 Φ)
    (hl : ∀ y, D⁻¹ ≤ |(fderiv ℝ Φ y).det|) (hu : ∀ y, |(fderiv ℝ Φ y).det| ≤ D)
    {h : X → ℝ≥0∞} (hh : Measurable h) (p : ℝ≥0∞) :
    eLpNorm (h ∘ Φ) p volume ≤ ENNReal.ofReal (D ^ (1/p).toReal) * eLpNorm h p volume ∧
      eLpNorm h p volume ≤
        ENNReal.ofReal (D ^ (1/p).toReal) * eLpNorm (h ∘ Φ) p volume := by
  have hc : ENNReal.ofReal D ≠ 0 := (ENNReal.ofReal_pos.mpr hD).ne'
  have hm := eLpNorm_map_measure (p := p) (μ := volume)
    hh.stronglyMeasurable.aestronglyMeasurable hΦ.continuous.measurable.aemeasurable
  rw [← hm,← ENNReal.ofReal_rpow_of_pos hD]
  exact ⟨(eLpNorm_mono_measure h (map_le hD hΦ hl)).trans
      (eLpNorm_smul_measure_of_ne_zero hc h p _).le,
    (eLpNorm_mono_measure h (volume_le hΦ hu)).trans
      (eLpNorm_smul_measure_of_ne_zero hc h p _).le⟩

end Measure

/-- Mixed norms under a planar diffeomorphism `Φ` of the labels. The scalar
is Borel on `[0,s] × ℝ²`. The exponents may be infinite, with `1/∞=0`. -/
theorem chart_norms (hs : 0 ≤ s) (hD : 1 ≤ D) (Φ : X ≃ X) (hΦ : ContDiff ℝ 1 Φ)
    (hl : ∀ y, D⁻¹ ≤ |(fderiv ℝ Φ y).det|) (hu : ∀ y, |(fderiv ℝ Φ y).det| ≤ D)
    (hF : Measurable fun z : Icc (0:ℝ) s × X => F (z.1,z.2)) (p q : ℝ≥0∞) :
    ENNReal.ofReal (D ^ (-(1/p).toReal)) * mixed s p q F ≤
        mixed s p q (fun z => F (z.1,Φ z.2)) ∧
      mixed s p q (fun z => F (z.1,Φ z.2)) ≤
        ENNReal.ofReal (D ^ (1/p).toReal) * mixed s p q F := by
  have h0 : 0 < D := one_pos.trans_le hD
  obtain ⟨h1,h2⟩ := comp_bounds h0 hΦ hl hu (measurable_rayTime hs hF q) p
  refine ⟨?_,h1⟩
  refine (mul_le_mul_right h2 _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _),← Real.rpow_add h0,
    neg_add_cancel,Real.rpow_zero,ENNReal.ofReal_one,one_mul]
  rfl

/-- The same estimate for a scalar continuous on the closed strip. -/
theorem chart_norms_continuous (hs : 0 ≤ s) (hD : 1 ≤ D) (Φ : X ≃ X) (hΦ : ContDiff ℝ 1 Φ)
    (hl : ∀ y, D⁻¹ ≤ |(fderiv ℝ Φ y).det|) (hu : ∀ y, |(fderiv ℝ Φ y).det| ≤ D)
    (hF : ContinuousOn F (Icc 0 s ×ˢ univ)) (p q : ℝ≥0∞) :
    ENNReal.ofReal (D ^ (-(1/p).toReal)) * mixed s p q F ≤
        mixed s p q (fun z => F (z.1,Φ z.2)) ∧
      mixed s p q (fun z => F (z.1,Φ z.2)) ≤
        ENNReal.ofReal (D ^ (1/p).toReal) * mixed s p q F :=
  chart_norms hs hD Φ hΦ hl hu (hF.comp_continuous (by fun_prop)
    fun z : Icc (0:ℝ) s × X => ⟨z.1.2,mem_univ _⟩).measurable p q

/-- The change of labels permutes the rays, so suprema of ray norms agree. -/
theorem iSup_rays (Φ : X ≃ X) (F : ℝ × X → ℝ) (s : ℝ) (q : ℝ≥0∞) :
    (⨆ y, rayTime s q fun t => F (t,Φ y)) = ⨆ z, rayTime s q fun t => F (t,z) :=
  Φ.iSup_comp (g := fun z => rayTime s q fun t => F (t,z))

end Curvature.Optical.FixedFace.Traces.Labels
