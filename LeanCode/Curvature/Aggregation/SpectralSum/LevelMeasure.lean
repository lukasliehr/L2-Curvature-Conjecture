import Curvature.Aggregation.SpectralSum.LevelChart

/-!
# The measures of the slab in the transported labels

For Lemma `st:fd147-1:localized-pairing`, the pairing at a fixed angle. The measure `dV₀ = dt dμ_t`
is the image of `bJ dv dt dy` under the chart `(v,t,y) ↦ (t,x(t,v,y))`, and `1/(2K) ≤ bJ ≤ 2K`.
Therefore integrals against `dV₀` can be taken in the labels, and the norms of `L²(dv dt dy)` cost
at most `2K³` in the squares. By `dt dA_t = J dt dy` on the faces, an amplitude `w` with own norm
`M` gives a coefficient `W = bJw` with `‖W(v,·)‖_{L²(dt dy)} ≤ 2KM` at every level `v`.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.PhaseSlab (lintegral_face lintegral_flatVolume)
open SpectralSum
open ScalarSmoothing (SpaceBounded slabMeasure_eq)
open TransportCap (Plane Regular square_norm)

namespace SpectralSum

/-- The measure `dt dy` on `[0,S] × ℝ²`. -/
abbrev labelMeasure (S : ℝ) : Measure (ℝ × Plane) := (volume.restrict (Icc 0 S)).prod volume

/-- The measure `dv dt dy` on `ℝ × [0,S] × ℝ²`. -/
abbrev levelMeasure (S : ℝ) : Measure (ℝ × (ℝ × Plane)) :=
  (volume : Measure ℝ).prod (labelMeasure S)

end SpectralSum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η) (θ : Sphere)

/-! ### The density -/

/-- The density `bJ` of `dV₀` in `dv dt dy`. -/
def levelWeight (q : ℝ × (ℝ × Plane)) : ℝ := X.b (X.levelMap θ q) θ *
  (X.charts.chart θ).areaDensity (projIcc 0 S X.datum.pos.le q.2.1) (q.1,q.2.2)

theorem levelWeight_eq {v : ℝ} {z : ℝ × Plane} (hz : z.1 ∈ Icc 0 S) : X.levelWeight θ (v,z) =
    X.b (z.1,(X.charts.chart θ).x z.1 (v,z.2)) θ *
      (X.charts.chart θ).areaDensity z.1 (v,z.2) := by
  rw [levelWeight,X.levelMap_eq θ hz]
  dsimp only
  rw [projIcc_of_mem X.datum.pos.le hz]

theorem levelArea_measurable : Measurable fun q : ℝ × (ℝ × Plane) =>
    (X.charts.chart θ).areaDensity (projIcc 0 S X.datum.pos.le q.2.1) (q.1,q.2.2) := by
  have h1 : Measurable fun q : ℝ × (ℝ × Plane) => (q.2.1,(q.1,q.2.2)) := by fun_prop
  have h2 := (X.charts.chart θ).areaDensity_measurable.comp h1
  exact h2

theorem levelWeight_measurable : Measurable (X.levelWeight θ) := by
  have h1 : Continuous fun q => X.b (X.levelMap θ q) θ :=
    X.level_pull_continuous θ (f := fun x => X.b x θ) (X.lapse_smooth.at_angle θ).continuousOn
  unfold levelWeight
  exact h1.measurable.mul (X.levelArea_measurable θ)

/-- `1/(2K) ≤ bJ ≤ 2K`. -/
theorem levelWeight_bounds (q : ℝ × (ℝ × Plane)) :
    (2 * C.K)⁻¹ ≤ X.levelWeight θ q ∧ X.levelWeight θ q ≤ 2 * C.K := by
  have hK : 0 < C.K := zero_lt_one.trans_le C.one_le_K
  have ht := (projIcc 0 S X.datum.pos.le q.2.1).property
  obtain ⟨h1,h2⟩ := (X.charts.chart θ).areaDensity_bounds C.one_le_K ht (q.1,q.2.2)
  obtain ⟨-,h3,h4⟩ := X.lapse_near (X.levelMap_time θ q) θ
  have hi : 0 < C.K⁻¹ := inv_pos.mpr hK
  constructor
  · rw [mul_inv]
    exact mul_le_mul (by linarith) h1 hi.le (by linarith)
  · exact mul_le_mul h4 h2 (hi.le.trans h1) zero_le_two

theorem levelWeight_pos (q : ℝ × (ℝ × Plane)) : 0 < X.levelWeight θ q :=
  (inv_pos.mpr (mul_pos two_pos (zero_lt_one.trans_le C.one_le_K))).trans_le
    (X.levelWeight_bounds θ q).1

/-! ### The measure on the slab -/

/-- `dV₀ = bJ dv dt dy`. -/
theorem flat_levels : X.dV₀ = ((levelMeasure S).withDensity
    fun q => ENNReal.ofReal (X.levelWeight θ q)).map (X.levelMap θ) := by
  have hT : Measurable (X.levelMap θ) := (X.levelMap_continuous θ).measurable
  have hw : Measurable fun q => ENNReal.ofReal (X.levelWeight θ q) :=
    (X.levelWeight_measurable θ).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  let g (q : ℝ × (ℝ × Plane)) : ℝ≥0∞ := ENNReal.ofReal (X.levelWeight θ q) * f (X.levelMap θ q)
  have hg : Measurable g := hw.mul (hf.comp hT)
  have h1 (v : ℝ) : ∫⁻ z, g (v,z) ∂labelMeasure S = ∫⁻ t in Icc 0 S, ∫⁻ y, g (v,(t,y)) :=
    lintegral_prod _ (hg.comp measurable_prodMk_left).aemeasurable
  have h2 : AEMeasurable (Function.uncurry fun (v t : ℝ) => ∫⁻ y, g (v,(t,y)))
      ((volume : Measure ℝ).prod (volume.restrict (Icc 0 S))) := by
    have h3 : Measurable fun a : (ℝ × ℝ) × Plane => g (a.1.1,(a.1.2,a.2)) :=
      hg.comp (by fun_prop)
    exact h3.lintegral_prod_right'.aemeasurable
  have h0 : ∫⁻ x, f x ∂((levelMeasure S).withDensity
      fun q => ENNReal.ofReal (X.levelWeight θ q)).map (X.levelMap θ) = ∫⁻ q, g q ∂levelMeasure S :=
    (lintegral_map hf hT).trans (lintegral_withDensity_eq_lintegral_mul _ hw (hf.comp hT))
  rw [h0]
  rw [lintegral_prod _ hg.aemeasurable]
  simp only [h1]
  rw [lintegral_lintegral_swap h2]
  refine (lintegral_flatVolume X.datum.slab hf).trans
    (setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_)
  have h4 : ∫⁻ z : ℝ × Plane, g (z.1,(t,z.2)) = ∫⁻ v, ∫⁻ y, g (v,(t,y)) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod _ (hg.comp (by fun_prop :
      Measurable fun z : ℝ × Plane => (z.1,(t,z.2)))).aemeasurable
  refine ((X.charts.chart θ).lintegral_slice (X.transport.regular θ) ht (g := fun x => f (t,x))
    (hf.comp measurable_prodMk_left)).trans (Eq.trans (lintegral_congr fun z => ?_) h4)
  have h5 := X.levelWeight_eq θ (v := z.1) (z := (t,z.2)) ht
  have h6 := X.levelMap_eq θ (v := z.1) (z := (t,z.2)) ht
  have h7 : TransportCap.lapse X.datum.slab (X.phase.phase θ) (t,(X.charts.chart θ).x t z) =
      X.b (t,(X.charts.chart θ).x t z) θ :=
    X.transport.lapse_eq (p := (t,(X.charts.chart θ).x t z)) ht θ
  have h8 : 0 ≤ X.b (t,(X.charts.chart θ).x t z) θ :=
    (X.lapse_pos (x := (t,(X.charts.chart θ).x t z)) ht θ).le
  change _ = ENNReal.ofReal (X.levelWeight θ (z.1,(t,z.2))) * f (X.levelMap θ (z.1,(t,z.2)))
  rw [h5,h6,h7]
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_mul h8]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrals against `dV₀` in the labels. -/
theorem integral_levels {F : ℝ × Space → E} (hF : AEStronglyMeasurable F X.dV₀) :
    ∫ x, F x ∂X.dV₀ = ∫ q, X.levelWeight θ q • F (X.levelMap θ q) ∂levelMeasure S := by
  have hT : Measurable (X.levelMap θ) := (X.levelMap_continuous θ).measurable
  have hF' : AEStronglyMeasurable F (((levelMeasure S).withDensity
      fun q => ENNReal.ofReal (X.levelWeight θ q)).map (X.levelMap θ)) := X.flat_levels θ ▸ hF
  refine (congrArg (fun μ : Measure (ℝ × Space) => ∫ x, F x ∂μ) (X.flat_levels θ)).trans ?_
  refine (integral_map hT.aemeasurable hF').trans ?_
  refine (integral_withDensity_eq_integral_toReal_smul
    (X.levelWeight_measurable θ).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top) _).trans ?_
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (X.levelWeight_pos θ q).le]

theorem integrable_levels {F : ℝ × Space → E} (hF : Integrable F X.dV₀) :
    Integrable (fun q => X.levelWeight θ q • F (X.levelMap θ q)) (levelMeasure S) := by
  have hT : Measurable (X.levelMap θ) := (X.levelMap_continuous θ).measurable
  have h1 : Integrable F (((levelMeasure S).withDensity
      fun q => ENNReal.ofReal (X.levelWeight θ q)).map (X.levelMap θ)) := X.flat_levels θ ▸ hF
  have h2 := (integrable_map_measure h1.1 hT.aemeasurable).mp h1
  have h3 := (integrable_withDensity_iff_integrable_smul'
    (X.levelWeight_measurable θ).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp h2
  refine h3.congr (.of_forall fun q => ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (X.levelWeight_pos θ q).le]

/-! ### Comparison of the norms -/

/-- `dv dt dy ≤ 2K dV₀`. -/
theorem levels_le_flat :
    (levelMeasure S).map (X.levelMap θ) ≤ ENNReal.ofReal (2 * C.K) • X.dV₀ := by
  have hK : 0 < 2 * C.K := mul_pos two_pos (zero_lt_one.trans_le C.one_le_K)
  have hT : Measurable (X.levelMap θ) := (X.levelMap_continuous θ).measurable
  have h1 : levelMeasure S ≤ ENNReal.ofReal (2 * C.K) • (levelMeasure S).withDensity
      fun q => ENNReal.ofReal (X.levelWeight θ q) := by
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    conv_lhs => rw [← withDensity_one (μ := levelMeasure S)]
    refine withDensity_mono (.of_forall fun q => ?_)
    change 1 ≤ ENNReal.ofReal (2 * C.K) * ENNReal.ofReal (X.levelWeight θ q)
    rw [← ENNReal.ofReal_mul hK.le,ENNReal.one_le_ofReal]
    exact (inv_le_iff_one_le_mul₀' hK).mp (X.levelWeight_bounds θ q).1
  refine (Measure.map_mono h1 hT).trans_eq ?_
  rw [Measure.map_smul,← X.flat_levels θ]

/-- `dV₀ ≤ K² dt dx`. -/
theorem levels_flat_slab : X.dV₀ ≤ ENNReal.ofReal (C.K ^ 2) • slabMeasure S := by
  rw [X.flat_density,slabMeasure,← closedSlab_prod,← withDensity_const]
  exact withDensity_mono ((ae_restrict_mem (slab_measurable S)).mono fun x hx =>
    ENNReal.ofReal_le_ofReal (X.rho_bounds hx.1).2)

/-- `dv dt dy ≤ 2K³ dt dx`. -/
theorem levels_le_slab :
    (levelMeasure S).map (X.levelMap θ) ≤ ENNReal.ofReal (2 * C.K ^ 3) • slabMeasure S := by
  have hK : 0 ≤ C.K := zero_le_one.trans C.one_le_K
  refine (X.levels_le_flat θ).trans (Measure.le_iff.mpr fun s hs => ?_)
  have h1 := Measure.le_iff.mp X.levels_flat_slab s hs
  rw [Measure.smul_apply,smul_eq_mul] at h1 ⊢
  rw [Measure.smul_apply,smul_eq_mul]
  refine (mul_le_mul_right h1 _).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The norm of a pulled-back field, `‖f ∘ x‖²_{L²(dv dt dy)} ≤ 2K³‖f‖²_{L²(dt dx)}`. -/
theorem level_norm_le {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {f : ℝ × Space → ε}
    (hf : AEStronglyMeasurable f (slabMeasure S)) :
    eLpNorm (fun q => f (X.levelMap θ q)) 2 (levelMeasure S) ^ 2 ≤
      ENNReal.ofReal (2 * C.K ^ 3) * eLpNorm f 2 (slabMeasure S) ^ 2 := by
  have hT : Measurable (X.levelMap θ) := (X.levelMap_continuous θ).measurable
  have h1 := X.levels_le_slab θ
  have h2 : AEStronglyMeasurable f ((levelMeasure S).map (X.levelMap θ)) :=
    hf.mono_ac (Measure.absolutelyContinuous_of_le_smul h1)
  have h3 : eLpNorm (fun q => f (X.levelMap θ q)) 2 (levelMeasure S) =
      eLpNorm f 2 ((levelMeasure S).map (X.levelMap θ)) :=
    (eLpNorm_map_measure h2 hT.aemeasurable).symm
  rw [h3,square_norm,square_norm,← smul_eq_mul,← lintegral_smul_measure]
  exact lintegral_mono' h1 le_rfl

/-! ### The coefficient on the faces -/

/-- The coefficient `W = bJw` in the labels. -/
def levelCoefficient (w : ℝ × Space → Sphere → ℝ) (q : ℝ × (ℝ × Plane)) : ℂ :=
  ((X.levelWeight θ q * w (X.levelMap θ q) θ : ℝ) : ℂ)

variable {w : ℝ × Space → Sphere → ℝ} {M : ℝ}

theorem levelCoefficient_measurable (hw : SmoothAmp S w) :
    Measurable (X.levelCoefficient θ w) :=
  Complex.measurable_ofReal.comp ((X.levelWeight_measurable θ).mul
    (X.level_pull_continuous θ (hw.at_angle θ).continuousOn).measurable)

/-- Integrals over a face in the labels, `dt dA_t = J dt dy`. -/
theorem lintegral_face_labels {f : ℝ × Space → ℝ≥0∞} (hf : Measurable f) (v : ℝ) :
    ∫⁻ x, f x ∂X.faceMeasure v θ = ∫⁻ t in Icc 0 S, ∫⁻ y,
      ENNReal.ofReal ((X.charts.chart θ).areaDensity t (v,y)) *
        f (t,(X.charts.chart θ).x t (v,y)) := by
  refine (lintegral_face X.phase hf v θ).trans
    (setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_)
  have h1 := (X.charts.chart θ).lintegral_section (X.transport.regular θ) ht v
    (f := fun x => f (t,x)) (hf.comp measurable_prodMk_left)
  rw [← TransportCap.area_phase X.phase (mem_univ θ)]
  exact h1

/-- `‖W(v,·)‖_{L²(dt dy)} ≤ 2KM` at every level. -/
theorem levelCoefficient_norm (hw : X.Own w M) (v : ℝ) :
    eLpNorm (fun z => X.levelCoefficient θ w (v,z)) 2 (labelMeasure S) ≤
      ENNReal.ofReal (2 * C.K * M) := by
  have hK1 := C.one_le_K
  have hK : 0 < C.K := zero_lt_one.trans_le hK1
  have hwc : ContinuousOn (fun x => w x θ) (closedSlab S) := (hw.smooth.at_angle θ).continuousOn
  let f : ℝ × Space → ℝ≥0∞ := (closedSlab S).indicator fun x => ‖w x θ‖ₑ ^ 2
  have hf : Measurable f := TransportCap.extend_measurable (slab_measurable S)
    ((hwc.restrict.measurable.enorm).pow_const 2)
  have h1 : eLpNorm (fun x => w x θ) 2 (X.faceMeasure v θ) ^ 2 = ∫⁻ x, f x ∂X.faceMeasure v θ := by
    rw [square_norm]
    exact lintegral_congr_ae ((X.face_slab v θ).mono fun x hx =>
      (indicator_of_mem hx fun x => ‖w x θ‖ₑ ^ 2).symm)
  have hm : Measurable fun z : ℝ × Plane => ‖X.levelCoefficient θ w (v,z)‖ₑ ^ 2 :=
    ((X.levelCoefficient_measurable θ hw.smooth).comp measurable_prodMk_left).enorm.pow_const 2
  have h2 : eLpNorm (fun z => X.levelCoefficient θ w (v,z)) 2 (labelMeasure S) ^ 2 ≤
      ENNReal.ofReal (4 * C.K) * eLpNorm (fun x => w x θ) 2 (X.faceMeasure v θ) ^ 2 := by
    rw [square_norm,h1,X.lintegral_face_labels θ hf,lintegral_prod _ hm.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    have h3 : f (t,(X.charts.chart θ).x t (v,y)) =
        ‖w (t,(X.charts.chart θ).x t (v,y)) θ‖ₑ ^ 2 :=
      indicator_of_mem (show (t,(X.charts.chart θ).x t (v,y)) ∈ closedSlab S from
        ⟨ht,mem_univ _⟩) fun x => ‖w x θ‖ₑ ^ 2
    obtain ⟨h4,h5⟩ := (X.charts.chart θ).areaDensity_bounds hK1 ht (v,y)
    obtain ⟨-,h6,h7⟩ := X.lapse_near (x := (t,(X.charts.chart θ).x t (v,y))) ht θ
    have hJ : 0 ≤ (X.charts.chart θ).areaDensity t (v,y) := (inv_pos.mpr hK).le.trans h4
    dsimp only
    rw [h3,levelCoefficient,X.levelWeight_eq θ (z := (t,y)) ht,X.levelMap_eq θ (z := (t,y)) ht]
    dsimp only
    rw [← ofReal_norm,Complex.norm_real,ofReal_norm,enorm_mul,
      Real.enorm_of_nonneg (mul_nonneg (by linarith) hJ),mul_pow,← mul_assoc,
      ← ENNReal.ofReal_pow (mul_nonneg (by linarith) hJ),
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    generalize X.b (t,(X.charts.chart θ).x t (v,y)) θ = b at h6 h7 ⊢
    generalize (X.charts.chart θ).areaDensity t (v,y) = j at h4 h5 hJ ⊢
    have h8 : b ^ 2 ≤ 4 := by nlinarith
    have h9 : j ^ 2 ≤ C.K * j := by nlinarith
    calc (b * j) ^ 2 = b ^ 2 * j ^ 2 := mul_pow b j 2
      _ ≤ 4 * (C.K * j) := mul_le_mul h8 h9 (sq_nonneg j) (by norm_num)
      _ = 4 * C.K * j := by ring
  have h3 : eLpNorm (fun z => X.levelCoefficient θ w (v,z)) 2 (labelMeasure S) ^ 2 ≤
      ENNReal.ofReal (2 * C.K * M) ^ 2 := by
    refine h2.trans ((mul_le_mul_right (pow_le_pow_left' (hw.face v θ) 2) _).trans ?_)
    have hM := hw.nonneg
    rw [← ENNReal.ofReal_pow hM,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (2 * C.K * M) ^ 2 = 4 * C.K ^ 2 * M ^ 2 := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg M)
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h3

/-! ### The pairing in the labels -/

/-- The pairing against a function of the phase, with the integral over the level outside. -/
theorem level_integral {Φ : ℝ → ℂ} (hΦ : Continuous Φ) (hw : SmoothAmp S w) {G : ℝ × Space → ℂ}
    (hG : ContinuousOn G (closedSlab S)) (hG₀ : SpaceBounded S G) :
    ∫ x, Φ (X.phase.u (x.1,x.2,θ)) * (w x θ : ℂ) * conj (G x) ∂X.dV₀ =
      ∫ v, Φ v * ∫ z, X.levelCoefficient θ w (v,z) * conj (G (X.levelMap θ (v,z)))
        ∂labelMeasure S := by
  have h1 : ContinuousOn (fun x : ℝ × Space =>
      Φ (X.phase.u (x.1,x.2,θ)) * (w x θ : ℂ) * conj (G x)) (closedSlab S) :=
    ((hΦ.comp_continuousOn (X.phase_smooth.at_angle θ).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn (hw.at_angle θ).continuousOn)).mul
        (Complex.continuous_conj.comp_continuousOn hG)
  have h2 : SpaceBounded S fun x : ℝ × Space =>
      Φ (X.phase.u (x.1,x.2,θ)) * (w x θ : ℂ) * conj (G x) := by
    obtain ⟨R,hR⟩ := hG₀
    refine ⟨R,fun x hx h => ?_⟩
    dsimp only
    rw [hR x hx h,map_zero,mul_zero]
  have h3 : Integrable (fun x : ℝ × Space =>
      Φ (X.phase.u (x.1,x.2,θ)) * (w x θ : ℂ) * conj (G x)) X.dV₀ :=
    ((h2.integrable h1).smul_measure ENNReal.ofReal_ne_top).mono_measure X.levels_flat_slab
  rw [X.integral_levels θ h3.1,integral_prod _ (X.integrable_levels θ h3)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [X.levelMap_phase θ (v,z),levelCoefficient,Complex.real_smul,Complex.ofReal_mul]
  ring

end SignedPrefix

end Curvature.Aggregation
