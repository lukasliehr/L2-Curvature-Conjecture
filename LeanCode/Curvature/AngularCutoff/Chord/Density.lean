import Curvature.AngularCutoff.Chord.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Area density in angle and chord coordinates

For `st:fm149-1:chord` the equal-area chart of the disk of radius two and
planar polar coordinates give the density `s ds dφ`. The substitution
`s = 2 sin (θ/2)` turns it into `sin θ dθ dφ`. Both formulas are equalities
of measures on the sphere, so they hold for every Borel function.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Real RealInnerProductSpace Topology ContDiff
noncomputable section

namespace Curvature.AngularCutoff.Chord
open Angular (Sphere Space σ planeAt planeAt_eq roundAngle)
open Initial.CapArea (Frame Plane disk disk_iff chart chart_apply chart_smooth lift_eq scale)

variable {α : Sphere} (E : Frame α)

/-- The point with chord length `p.1` from the centre and azimuth `p.2`. -/
def chordal (p : ℝ × ℝ) : Sphere := angular E (2 * Real.arcsin (p.1 / 2), p.2)

theorem chordal_continuous : Continuous (chordal E) :=
  (angular_continuous E).comp (by fun_prop)

theorem chordal_coe {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 2) :
    (chordal E p).val =
      (1 - p.1 ^ 2 / 2) • α.val + (p.1 * √(1 - p.1 ^ 2 / 4)) • ray E p.2 := by
  have hs : Real.sin (Real.arcsin (p.1 / 2)) = p.1 / 2 :=
    Real.sin_arcsin (by linarith [hp.1]) (by linarith [hp.2])
  rw [chordal, angular_coe, Real.cos_two_mul_eq_one_sub, Real.sin_two_mul, hs, Real.cos_arcsin]
  congr 2
  · ring
  · rw [show 1 - (p.1 / 2) ^ 2 = 1 - p.1 ^ 2 / 4 by ring]
    ring

theorem half_angle {θ : ℝ} (hθ : θ ∈ Icc 0 π) : 2 * Real.arcsin (2 * Real.sin (θ / 2) / 2) = θ := by
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos])
    (by linarith [hθ.2])]
  ring

/-- The two sets of coordinates are related by `s = 2 sin (θ/2)`. -/
theorem chordal_angle {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 π) :
    chordal E (2 * Real.sin (p.1 / 2), p.2) = angular E p := by
  rw [chordal, half_angle hp]

/-- The first coordinate is the chord length, including both endpoints. -/
theorem chordal_dist {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 2) : ‖(chordal E p).val - α.val‖ = p.1 := by
  have ha : 2 * Real.arcsin (p.1 / 2) ∈ Icc 0 π :=
    ⟨mul_nonneg zero_le_two (Real.arcsin_nonneg.mpr (by linarith [hp.1])),
      by linarith [Real.arcsin_le_pi_div_two (p.1 / 2)]⟩
  rw [norm_sub_rev, Angular.chord_eq, chordal, angular_angle E ha,
    mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
    Real.sin_arcsin (by linarith [hp.1]) (by linarith [hp.2])]
  ring

theorem angular_dist {p : ℝ × ℝ} (hp : p.1 ∈ Icc 0 π) :
    ‖(angular E p).val - α.val‖ = 2 * Real.sin (p.1 / 2) := by
  rw [norm_sub_rev, Angular.chord_eq, angular_angle E hp]

/-- The equal-area disk chart in any orthonormal frame. -/
theorem disk_measure : (volume.restrict disk).map (chart E) = σ := by
  have hd : MeasurableSet disk := measurableSet_ball
  have hm : AEMeasurable (chart E) (volume.restrict disk) :=
    (chart_smooth E).continuousOn.aemeasurable hd
  have hn : σ {-α} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr (antipode_omitted E)) (omitted_null E)
  refine Measure.ext fun C hC => ?_
  have hs : C \ {-α} ⊆ chart E '' disk := by
    rw [Initial.CapArea.chart_range]
    exact fun _ h => h.2
  rw [Measure.map_apply_of_aemeasurable hm hC, Measure.restrict_apply' hd,
    ← measure_sdiff_null hn, sphere_chart_density Angular.space_finrank_three.out isOpen_ball
      (Initial.CapArea.chart_injective E) ((Initial.CapArea.ambient_smooth E).of_le (by simp))
      (hC.diff (measurableSet_singleton _)) hs]
  have he : disk ∩ chart E ⁻¹' (C \ {-α}) = chart E ⁻¹' C ∩ disk := by
    ext v
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, Initial.CapArea.chart_ne E h.2⟩⟩
  change _ = ∫⁻ y in disk ∩ chart E ⁻¹' (C \ {-α}), _
  rw [he]
  symm
  refine Eq.trans (lintegral_congr_ae (g := fun _ => (1 : ℝ≥0∞)) ?_) (by simp)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
    (ae_restrict_mem (μ := (volume : Measure Plane)) hd)] with v hv
  rw [Initial.CapArea.density E hv, ENNReal.ofReal_one]

/-- The planar vector with both Cartesian coordinates reversed. -/
def reflect : (ℝ × ℝ) ≃ᵐ Plane :=
  ((MeasurableEquiv.neg (ℝ × ℝ)).trans (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem reflect_apply (q : ℝ × ℝ) : reflect q = !₂[-q.1, -q.2] := rfl

theorem reflect_preserving : MeasurePreserving reflect volume volume :=
  ((PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm).comp
    (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ)))

theorem reflect_norm {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ‖reflect (p.1 * Real.cos p.2, p.1 * Real.sin p.2)‖ = p.1 := by
  rw [reflect_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Real.norm_eq_abs, sq_abs]
  rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 by
    linear_combination p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2, Real.sqrt_sq hp]

theorem chart_reflect {p : ℝ × ℝ} (hp : p.1 ∈ Ioo 0 2) :
    chart E (reflect (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) = chordal E (p.1, p.2 + π) := by
  have hn := reflect_norm (p := p) hp.1.le
  apply Subtype.ext
  rw [chart_apply E (disk_iff.mpr (hn.trans_lt hp.2)),
    chordal_coe E (p := (p.1, p.2 + π)) ⟨hp.1.le, hp.2.le⟩, Initial.CapArea.image, scale, hn,
    lift_eq, Fin.sum_univ_two, reflect_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ray, Real.cos_add_pi, Real.sin_add_pi]
  module

/-- The open rectangle of chords and azimuths. -/
def chordRectangle : Set (ℝ × ℝ) := Ioo 0 2 ×ˢ Ioo 0 (2 * π)

theorem measurable_rectangle : MeasurableSet rectangle := measurableSet_Ioo.prod measurableSet_Ioo

theorem measurable_chordRectangle : MeasurableSet chordRectangle :=
  measurableSet_Ioo.prod measurableSet_Ioo

/-- The density `sin θ dθ dφ` on the angular rectangle. -/
def angleMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict rectangle).withDensity fun p => ENNReal.ofReal (Real.sin p.1)

/-- The density `s ds dφ` on the chordal rectangle. -/
def chordMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict chordRectangle).withDensity fun p => ENNReal.ofReal p.1

theorem lintegral_chordMeasure {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂chordMeasure = ∫⁻ p in chordRectangle, ENNReal.ofReal p.1 * f p :=
  lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf

theorem lintegral_angleMeasure {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂angleMeasure = ∫⁻ p in rectangle, ENNReal.ofReal (Real.sin p.1) * f p :=
  lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf

theorem shift_rectangle (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p in Ioo 0 2 ×ˢ Ioo (-π) π, g (p.1, p.2 + π) = ∫⁻ p in chordRectangle, g p := by
  have hm := measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (0, π)
  have he : (fun p : ℝ × ℝ => p + (0, π)) ⁻¹' chordRectangle = Ioo 0 2 ×ˢ Ioo (-π) π := by
    ext p
    simp only [chordRectangle, mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, add_zero,
      mem_Ioo]
    constructor <;> rintro ⟨h, h₁, h₂⟩ <;> exact ⟨h, by linarith, by linarith⟩
  rw [← hm.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) g chordRectangle, he]
  simp only [Prod.add_def, add_zero]

/-- Surface integration in chord coordinates. -/
theorem lintegral_chord (f : Sphere → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ w, f w ∂σ = ∫⁻ p in chordRectangle, ENNReal.ofReal p.1 * f (chordal E p) := by
  have hd : MeasurableSet disk := measurableSet_ball
  rw [← disk_measure E, lintegral_map' hf.aemeasurable
    ((chart_smooth E).continuousOn.aemeasurable hd), ← lintegral_indicator hd,
    ← reflect_preserving.lintegral_comp_emb reflect.measurableEmbedding,
    ← lintegral_comp_polarCoord_symm, ← shift_rectangle]
  have ht : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  rw [← lintegral_indicator ht, ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ polarCoord.target
  · have hn := reflect_norm (p := p) (show 0 < p.1 from hp.1).le
    rw [indicator_of_mem hp, polarCoord_symm_apply]
    by_cases h₂ : p.1 < 2
    · rw [indicator_of_mem (disk_iff.mpr (hn.trans_lt h₂)),
        indicator_of_mem (show p ∈ Ioo 0 2 ×ˢ Ioo (-π) π from ⟨⟨hp.1, h₂⟩, hp.2⟩),
        chart_reflect E ⟨hp.1, h₂⟩, smul_eq_mul]
    · rw [indicator_of_notMem (fun h => h₂ (hn.symm.trans_lt (disk_iff.mp h))),
        indicator_of_notMem (fun h : p ∈ Ioo 0 2 ×ˢ Ioo (-π) π => h₂ h.1.2), smul_zero]
  · rw [indicator_of_notMem hp, indicator_of_notMem
      (fun h : p ∈ Ioo 0 2 ×ˢ Ioo (-π) π => hp ⟨h.1.1, h.2⟩)]

/-- The surface measure has density `s ds dφ` in chord coordinates. -/
theorem chord_density : chordMeasure.map (chordal E) = σ :=
  Measure.ext_of_lintegral _ fun f hf => by
    rw [lintegral_map hf (chordal_continuous E).measurable, lintegral_chord E f hf]
    exact lintegral_chordMeasure (hf.comp (chordal_continuous E).measurable)

/-- The substitution from angles to chords. -/
def toChord (p : ℝ × ℝ) : ℝ × ℝ := (2 * Real.sin (p.1 / 2), p.2)

theorem toChord_deriv (θ : ℝ) :
    HasDerivAt (fun t => 2 * Real.sin (t / 2)) (Real.cos (θ / 2)) θ := by
  refine (((Real.hasDerivAt_sin (θ / 2)).comp θ
    ((hasDerivAt_id' θ).div_const 2)).const_mul 2).congr_deriv ?_
  ring

/-- Pointwise form of `sin θ dθ = s ds`. -/
theorem density_product (θ : ℝ) :
    2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
  rw [← Real.sin_two_mul, mul_div_cancel₀ _ (two_ne_zero' ℝ)]

theorem toChord_bijective : BijOn toChord rectangle chordRectangle := by
  refine ⟨fun p hp => ⟨⟨?_, ?_⟩, hp.2⟩, fun p hp q hq h => ?_, fun p hp => ?_⟩
  · exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hp.1.1])
      (by linarith [hp.1.1, hp.1.2]))
  · have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := p.1 / 2) (y := π / 2)
      (by linarith [hp.1.1, Real.pi_pos]) le_rfl (by linarith [hp.1.2])
    rw [Real.sin_pi_div_two] at h
    change 2 * Real.sin (p.1 / 2) < 2
    linarith
  · have h₁ := congrArg (fun q : ℝ × ℝ => 2 * Real.arcsin (q.1 / 2)) h
    simp only [toChord] at h₁
    rw [half_angle (Ioo_subset_Icc_self hp.1), half_angle (Ioo_subset_Icc_self hq.1)] at h₁
    exact Prod.ext h₁ (show (toChord p).2 = (toChord q).2 from congrArg Prod.snd h)
  · have h₀ : 0 < Real.arcsin (p.1 / 2) := Real.arcsin_pos.mpr (by linarith [hp.1.1])
    have h₁ : Real.arcsin (p.1 / 2) < π / 2 :=
      Real.arcsin_lt_pi_div_two.mpr (by linarith [hp.1.2])
    refine ⟨(2 * Real.arcsin (p.1 / 2), p.2), ⟨⟨by linarith, by linarith⟩, hp.2⟩, ?_⟩
    refine Prod.ext ?_ rfl
    change 2 * Real.sin (2 * Real.arcsin (p.1 / 2) / 2) = p.1
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
      Real.sin_arcsin (by linarith [hp.1.1]) (by linarith [hp.1.2])]
    ring

/-- The derivative of the substitution. -/
def chordDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos (p.1 / 2))).prodMap (ContinuousLinearMap.id ℝ ℝ)

theorem toChord_fderiv (p : ℝ × ℝ) : HasFDerivAt toChord (chordDeriv p) p :=
  HasFDerivAt.prodMap p (toChord_deriv p.1).hasFDerivAt (hasFDerivAt_id p.2)

theorem chordDeriv_det (p : ℝ × ℝ) : (chordDeriv p).det = Real.cos (p.1 / 2) := by
  rw [chordDeriv, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
  simp [LinearMap.det_ring]

theorem toChord_continuous : Continuous toChord :=
  (by fun_prop : Continuous fun p : ℝ × ℝ => (2 * Real.sin (p.1 / 2), p.2))

theorem toChord_factor {p : ℝ × ℝ} (hp : p ∈ rectangle) :
    ENNReal.ofReal |(chordDeriv p).det| * ENNReal.ofReal (toChord p).1 =
      ENNReal.ofReal (Real.sin p.1) := by
  have h₀ : 0 ≤ Real.cos (p.1 / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hp.1.1, Real.pi_pos], by linarith [hp.1.2]⟩
  rw [chordDeriv_det, abs_of_nonneg h₀, ← ENNReal.ofReal_mul h₀, mul_comm]
  exact congrArg ENNReal.ofReal (density_product p.1)

/-- The equality `sin θ dθ dφ = s ds dφ` of the two densities. -/
theorem density_change : angleMeasure.map toChord = chordMeasure := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf toChord_continuous.measurable]
  refine (lintegral_angleMeasure (hf.comp toChord_continuous.measurable)).trans ?_
  rw [lintegral_chordMeasure hf, ← toChord_bijective.image_eq,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurable_rectangle
      (fun p _ => (toChord_fderiv p).hasFDerivWithinAt) toChord_bijective.injOn]
  refine setLIntegral_congr_fun measurable_rectangle fun p hp => ?_
  rw [← mul_assoc, toChord_factor hp]
  rfl

/-- The surface measure has density `sin θ dθ dφ` in angular coordinates. -/
theorem angle_density : angleMeasure.map (angular E) = σ := by
  rw [← chord_density E, ← density_change, Measure.map_map (chordal_continuous E).measurable
    toChord_continuous.measurable]
  refine Measure.map_congr ?_
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurable_rectangle] with p hp
  exact (chordal_angle E (Ioo_subset_Icc_self hp.1)).symm

/-- Surface integration in angular coordinates. -/
theorem lintegral_angle (f : Sphere → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ w, f w ∂σ = ∫⁻ p in rectangle, ENNReal.ofReal (Real.sin p.1) * f (angular E p) := by
  rw [← angle_density E, lintegral_map hf (angular_continuous E).measurable]
  exact lintegral_angleMeasure (hf.comp (angular_continuous E).measurable)

/-- Iterated form on meridians. -/
theorem lintegral_meridians (f : Sphere → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ w, f w ∂σ = ∫⁻ φ in Ioo 0 (2 * π), ∫⁻ θ in Ioo 0 π,
      ENNReal.ofReal (Real.sin θ) * f (angular E (θ, φ)) := by
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.sin p.1) * f (angular E p) :=
    Measurable.mul (by fun_prop) (hf.comp (angular_continuous E).measurable)
  rw [lintegral_angle E f hf, rectangle, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hm.aemeasurable]

end Curvature.AngularCutoff.Chord
