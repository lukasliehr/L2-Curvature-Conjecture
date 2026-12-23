import Curvature.Aggregation.SpectralSum.ShellSplit

/-!
# The pairing with an output in polar coordinates

For Lemma `st:fd147-1:localized-pairing`. On a shell
`A_w(λ⁻¹h)(x) = ∫_{S²} F(u(x,ω),ω)w(x,ω) dω` with `F(v,ω) = ∫_{I_j} e^{iλv}λh(λω) dλ`. For a test
`f` with bounded support the integral over the slab and the integral over the sphere can be
exchanged, since `w` is bounded on the compact cylinder and `λ⁻¹h` is integrable. The functions
`λ ↦ λh(λω)` are in `L²(I_j)` for almost every `ω` with `∫_{S²}∫_{I_j}|λh(λω)|² dλdω ≤ ‖h‖²`. A
bound at almost every fixed angle therefore gives the bound of the pairing, by the Cauchy--Schwarz
inequality on the sphere of mass `4π`.
-/

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere σ)
open ScalarSmoothing (SpaceBounded)
open Spectral hiding annulus
open SpectralSum
open Strichartz (inversePower)
open TransportCap.Datum (ray_norm)

namespace SpectralSum

variable {j : ℕ} {h : Space → ℂ}

/-- The radial function `λ ↦ λh(λω)`. -/
def rayPart (h : Space → ℂ) (ω : Sphere) (l : ℝ) : ℂ := (l:ℂ) * h (l • (ω : Space))

theorem ray_octave (ω : Sphere) {l : ℝ} (hl : 0 < l) :
    l • (ω : Space) ∈ octave j ↔ l ∈ Ico ((2:ℝ)^j) (2^(j+1)) := by
  rw [octave,mem_setOf_eq,ray_norm ω hl,mem_Ico]

theorem shell_positive (j : ℕ) : Ico ((2:ℝ)^j) (2^(j+1)) ⊆ Ioi 0 :=
  fun _ hl => (pow_pos two_pos j : (0:ℝ) < 2^j).trans_le hl.1

theorem rayPart_measurable (hh : Measurable h) :
    Measurable fun z : Sphere × ℝ => rayPart h z.1 z.2 :=
  (Complex.measurable_ofReal.comp measurable_snd).mul (hh.comp
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable)

/-- `∫_{S²}∫_{I_j}|λh(λω)|² dλdω ≤ ‖h‖²`. -/
theorem rayPart_energy (hh : Measurable h) (j : ℕ) :
    ∫⁻ ω : Sphere, ∫⁻ l in Ico ((2:ℝ)^j) (2^(j+1)), ‖rayPart h ω l‖ₑ ^ 2 ∂volume ∂σ ≤
      eLpNorm h 2 volume ^ 2 := by
  rw [square_polar hh]
  refine lintegral_mono fun ω => ?_
  refine (lintegral_mono_set (shell_positive j)).trans
    (setLIntegral_mono' measurableSet_Ioi fun l hl => ?_)
  rw [rayPart,enorm_mul,mul_pow,← ofReal_norm (l:ℂ),Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt hl),ENNReal.ofReal_pow (le_of_lt hl)]

/-- `∫_{S²}∫_{I_j}|λh(λω)| dλdω ≤ ∫|ξ|⁻¹|h|dξ`. -/
theorem rayPart_mass (hi : Measurable (inversePower 1 h)) (j : ℕ) :
    ∫⁻ ω : Sphere, ∫⁻ l in Ico ((2:ℝ)^j) (2^(j+1)), ‖rayPart h ω l‖ₑ ∂volume ∂σ ≤
      ∫⁻ ξ, ‖inversePower 1 h ξ‖ₑ := by
  rw [(Coarea.Polar.polar_nonneg hi.enorm).2.1]
  refine lintegral_mono fun ω => ?_
  refine (lintegral_mono_set (shell_positive j)).trans
    (setLIntegral_mono' measurableSet_Ioi fun l hl => ?_)
  have hl0 : (0:ℝ) < l := hl
  have h1 : (l:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl0.ne'
  have h2 : rayPart h ω l = ((l^2 : ℝ) : ℂ) * inversePower 1 h (l • (ω : Space)) := by
    rw [rayPart,inversePower,pow_one,ray_norm ω hl0,Complex.ofReal_pow,sq,mul_assoc,
      mul_inv_cancel_left₀ h1]
  rw [h2,enorm_mul,← ofReal_norm ((l^2 : ℝ) : ℂ),Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg l)]
  rfl

theorem rayPart_integrable (d : Datum (octave j) h) :
    Integrable (fun z : Sphere × ℝ => rayPart h z.1 z.2)
      (σ.prod (volume.restrict (Ico ((2:ℝ)^j) (2^(j+1))))) := by
  have hm := rayPart_measurable d.borel
  have d1 := (octave_shift d).1.1
  have hδ : (0:ℝ) < 2^j := pow_pos two_pos j
  refine ⟨hm.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
  rw [lintegral_prod _ hm.enorm.aemeasurable]
  exact (rayPart_mass d1.borel j).trans_lt (hasFiniteIntegral_iff_enorm.mp
    ((d1.mono (octave_band j)).integrable (band_support hδ)).2)

/-- For almost every direction the radial function is in `L²(I_j)`. -/
theorem rayPart_memLp (d : Datum (octave j) h) : ∀ᵐ ω ∂σ,
    MemLp (rayPart h ω) 2 (volume.restrict (Ico ((2:ℝ)^j) (2^(j+1)))) := by
  have hm := rayPart_measurable d.borel
  have h1 : Measurable fun ω : Sphere =>
      ∫⁻ l in Ico ((2:ℝ)^j) (2^(j+1)), ‖rayPart h ω l‖ₑ ^ 2 :=
    (hm.enorm.pow_const 2).lintegral_prod_right'
  have h2 := ae_lt_top h1 ((rayPart_energy d.borel j).trans_lt
    (ENNReal.pow_lt_top d.square.2)).ne
  refine h2.mono fun ω hω => ⟨(hm.comp measurable_prodMk_left).aestronglyMeasurable,?_⟩
  rw [← Initial.RadialPlancherel.square] at hω
  exact (ENNReal.pow_lt_top_iff.mp hω).resolve_right two_ne_zero

end SpectralSum

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {z : ℝ × Space → Sphere → ℝ} {j : ℕ} {h : Space → ℂ}

/-- The oscillatory integral `F(u(x,ω),ω)` over one shell. -/
def rayWave (j : ℕ) (h : Space → ℂ) (x : ℝ × Space) (ω : Sphere) : ℂ :=
  ∫ l in Ico ((2:ℝ)^j) (2^(j+1)),
    Complex.exp (Complex.I * ↑(l * X.phase.u (x.1,x.2,ω))) * rayPart h ω l

/-- `A_z(λ⁻¹h)(x) = ∫_{S²}F(u(x,ω),ω)z(x,ω) dω` on one shell. -/
theorem out_rays (hz : SmoothAmp S z) (d : Datum (octave j) h) {x : ℝ × Space}
    (hx : x.1 ∈ Icc 0 S) :
    X.out z (inversePower 1 h) x = ∫ ω, X.rayWave j h x ω * (z x ω : ℂ) ∂σ := by
  have d1 := (octave_shift d).1.1
  have hδ : (0:ℝ) < 2^j := pow_pos two_pos j
  refine (X.synth_polar hx (hz.ofReal.fibre hx)
    ((d1.mono (octave_band j)).integrable (band_support hδ)) d1.borel).trans
      (integral_congr_ae (.of_forall fun ω => ?_))
  have h1 (l : ℝ) (hl : 0 < l) : l ^ 2 • ((Complex.exp (Complex.I * ↑(l * X.phase.u (x.1,x.2,ω))) *
      inversePower 1 h (l • (ω : Space))) • (z x ω : ℂ)) =
        Complex.exp (Complex.I * ↑(l * X.phase.u (x.1,x.2,ω))) * rayPart h ω l * (z x ω : ℂ) := by
    have h2 : (l:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
    rw [rayPart,inversePower,pow_one,ray_norm ω hl,smul_eq_mul,Complex.real_smul,
      Complex.ofReal_pow]
    field_simp
  change ∫ l in Ioi (0:ℝ), l ^ 2 • ((Complex.exp (Complex.I * ↑(l * X.phase.u (x.1,x.2,ω))) *
      inversePower 1 h (l • (ω : Space))) • (z x ω : ℂ)) = X.rayWave j h x ω * (z x ω : ℂ)
  rw [setIntegral_congr_fun measurableSet_Ioi h1,rayWave,← integral_mul_const]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (shell_positive j)
    fun l hl => ?_
  have h3 : h (l • (ω : Space)) = 0 := d.off _ fun h4 => hl.2 ((ray_octave ω hl.1).mp h4)
  rw [rayPart,h3,mul_zero,mul_zero,zero_mul]

/-- A field which is continuous on the slab times the sphere is measurable for `dV₀ × dω`. -/
theorem amp_measurable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {a : ℝ × Space → Sphere → E}
    (ha : ContinuousOn (fun q : (ℝ × Space) × Sphere => a q.1 q.2) (closedSlab S ×ˢ univ))
    [SFinite X.dV₀] :
    AEStronglyMeasurable (fun q : (ℝ × Space) × Sphere => a q.1 q.2) (X.dV₀.prod σ) := by
  have h1 : (X.dV₀.prod σ).restrict (closedSlab S ×ˢ univ) = X.dV₀.prod σ := by
    rw [← Measure.prod_restrict,X.flat_restrict,Measure.restrict_univ]
  rw [← h1]
  exact ha.aestronglyMeasurable ((slab_measurable S).prod MeasurableSet.univ)

theorem flat_sfinite : SFinite X.dV₀ := by
  rw [X.flat_density]
  infer_instance

/-- Absolute convergence for a test with bounded support. -/
theorem rays_integrable (hz : SmoothAmp S z) (d : Datum (octave j) h) {f : ℝ × Space → ℂ}
    (hf : ContinuousOn f (closedSlab S)) (h0 : SpaceBounded S f) [SFinite X.dV₀] :
    Integrable (fun q : (ℝ × Space) × Sphere =>
      X.rayWave j h q.1 q.2 * (z q.1 q.2 : ℂ) * conj (f q.1)) (X.dV₀.prod σ) := by
  have hm := rayPart_measurable d.borel
  have hu : AEMeasurable (fun q : (ℝ × Space) × Sphere => X.phase.u (q.1.1,q.1.2,q.2))
      (X.dV₀.prod σ) := (X.amp_measurable (a := fun x θ => X.phase.u (x.1,x.2,θ))
    X.phase_smooth.continuousOn).aemeasurable
  have h1 : AEStronglyMeasurable (fun q : ((ℝ × Space) × Sphere) × ℝ =>
      Complex.exp (Complex.I * ↑(q.2 * X.phase.u (q.1.1.1,q.1.1.2,q.1.2))) * rayPart h q.1.2 q.2)
        ((X.dV₀.prod σ).prod (volume.restrict (Ico ((2:ℝ)^j) (2^(j+1))))) := by
    refine AEStronglyMeasurable.mul (AEMeasurable.aestronglyMeasurable ?_)
      (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    exact Complex.measurable_exp.comp_aemeasurable ((Complex.measurable_ofReal.comp_aemeasurable
      (measurable_snd.aemeasurable.mul hu.comp_fst)).const_mul _)
  have h2 : AEStronglyMeasurable (fun q : (ℝ × Space) × Sphere => X.rayWave j h q.1 q.2)
      (X.dV₀.prod σ) := h1.integral_prod_right'
  have h3 : AEStronglyMeasurable (fun q : (ℝ × Space) × Sphere => conj (f q.1)) (X.dV₀.prod σ) :=
    X.amp_measurable (a := fun x _ => conj (f x)) (Complex.continuous_conj.comp_continuousOn
      (hf.comp continuousOn_fst fun q hq => hq.1))
  have h4 : AEStronglyMeasurable (fun q : (ℝ × Space) × Sphere => (z q.1 q.2 : ℂ)) (X.dV₀.prod σ) :=
    X.amp_measurable (a := fun x θ => (z x θ : ℂ)) hz.ofReal.continuousOn
  -- the bound of the amplitude on the support of the test
  obtain ⟨R,hR⟩ := h0
  have hQ : IsCompact ((Icc 0 S ×ˢ closedBall (0:Space) R) ×ˢ (univ : Set Sphere)) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod isCompact_univ
  obtain ⟨Z,hZ⟩ := hQ.exists_bound_of_continuousOn (hz.continuousOn.mono
    (prod_mono_left (prod_mono_right (subset_univ _))))
  have hN : Integrable (fun ω : Sphere =>
      ∫ l in Ico ((2:ℝ)^j) (2^(j+1)), ‖rayPart h ω l‖) σ :=
    (rayPart_integrable d).norm.integral_prod_left
  have hf1 : Integrable (fun x => |Z| * ‖f x‖) X.dV₀ :=
    (X.flat_integrable hf ⟨R,hR⟩).norm.const_mul _
  refine (hf1.mul_prod hN).mono' ((h2.mul h4).mul h3) ?_
  refine (Measure.quasiMeasurePreserving_fst.ae X.flat_mem).mono fun q hq => ?_
  have h5 : ‖X.rayWave j h q.1 q.2‖ ≤ ∫ l in Ico ((2:ℝ)^j) (2^(j+1)), ‖rayPart h q.2 l‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun l => ?_))
    simp only [norm_mul,Spectral.phase_norm,one_mul]
  rw [norm_mul,norm_mul,Complex.norm_conj,mul_comm (|Z| * _)]
  by_cases hq2 : R < ‖q.1.2‖
  · rw [hR q.1 hq hq2,norm_zero,mul_zero,mul_zero,mul_zero]
  · have h6 : ‖(z q.1 q.2 : ℂ)‖ ≤ |Z| := by
      rw [Complex.norm_real]
      refine (hZ q ⟨⟨hq,?_⟩,mem_univ _⟩).trans (le_abs_self Z)
      rw [mem_closedBall_zero_iff]
      exact not_lt.mp hq2
    rw [mul_assoc]
    exact mul_le_mul h5 (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)) (by positivity)
      ((norm_nonneg _).trans h5)

/-- The pairing of `A_z(λ⁻¹h)` with a test as an integral over the sphere. -/
theorem out_pairing_rays (hz : SmoothAmp S z) (d : Datum (octave j) h) {f : ℝ × Space → ℂ}
    (hf : ContinuousOn f (closedSlab S)) (h0 : SpaceBounded S f) :
    Integrable (fun ω => ∫ x, X.rayWave j h x ω * (z x ω : ℂ) * conj (f x) ∂X.dV₀) σ ∧
    ∫ x, X.out z (inversePower 1 h) x * conj (f x) ∂X.dV₀ =
      ∫ ω, ∫ x, X.rayWave j h x ω * (z x ω : ℂ) * conj (f x) ∂X.dV₀ ∂σ := by
  haveI := X.flat_sfinite
  have h1 := X.rays_integrable hz d hf h0
  refine ⟨h1.integral_prod_right,?_⟩
  rw [← integral_integral_swap h1]
  refine integral_congr_ae (X.flat_mem.mono fun x hx => ?_)
  change X.out z (inversePower 1 h) x * conj (f x) = _
  rw [X.out_rays hz d hx,← integral_mul_const]

/-- A bound at every fixed good angle gives the bound of the sum of the pairings, by the
Cauchy--Schwarz inequality on the sphere of mass `4π`. -/
theorem angular_pairing (hz : SmoothAmp S z) {L : ℝ} {n : ℕ} (hn : L < 2^(n+1))
    (d : Datum (band 1 L) h) {G : ℕ → ℝ × Space → ℂ}
    (hG : ∀ j ∈ Finset.range (n+1), ContinuousOn (G j) (closedSlab S) ∧ SpaceBounded S (G j))
    {K₁ P : ℝ≥0∞} (hL : ∀ (θ : Sphere) (q : ℕ → ℝ → ℂ), (∀ j ∈ Finset.range (n+1),
        MemLp (q j) 2 (volume.restrict (Ico ((2:ℝ)^j) (2^(j+1))))) →
      ‖∑ j ∈ Finset.range (n+1), ∫ x, (∫ l in Ico ((2:ℝ)^j) (2^(j+1)),
        Complex.exp (Complex.I * ↑(l * X.phase.u (x.1,x.2,θ))) * q j l) * (z x θ : ℂ) *
          conj (G j x) ∂X.dV₀‖ₑ ≤
        K₁ * (∑ j ∈ Finset.range (n+1), ∫⁻ l in Ico ((2:ℝ)^j) (2^(j+1)), ‖q j l‖ₑ ^ 2) ^
          (1/2 : ℝ) * P) :
    ‖∑ j ∈ Finset.range (n+1), ∫ x, X.out z (inversePower 1 (shellPart h j)) x * conj (G j x)
      ∂X.dV₀‖ₑ ≤ K₁ * (ENNReal.ofReal (√(4 * Real.pi)) * eLpNorm h 2 volume) * P := by
  have dj (j : ℕ) := shellPart_datum d j
  have h1 (j) (hj : j ∈ Finset.range (n+1)) := X.out_pairing_rays hz (dj j) (hG j hj).1 (hG j hj).2
  let E : Sphere → ℝ≥0∞ := fun ω => ∑ j ∈ Finset.range (n+1),
    ∫⁻ l in Ico ((2:ℝ)^j) (2^(j+1)), ‖rayPart (shellPart h j) ω l‖ₑ ^ 2
  have hE1 (j : ℕ) : Measurable fun ω : Sphere =>
      ∫⁻ l in Ico ((2:ℝ)^j) (2^(j+1)), ‖rayPart (shellPart h j) ω l‖ₑ ^ 2 :=
    ((rayPart_measurable (dj j).borel).enorm.pow_const 2).lintegral_prod_right'
  have hE : Measurable E := Finset.measurable_fun_sum _ fun j _ => hE1 j
  have hE2 : ∫⁻ ω, E ω ∂σ ≤ eLpNorm h 2 volume ^ 2 := by
    rw [lintegral_finsetSum _ fun j _ => hE1 j,← shellPart_norm hn d]
    exact Finset.sum_le_sum fun j _ => rayPart_energy (dj j).borel j
  have h2 : ∫⁻ ω, E ω ^ (1/2 : ℝ) ∂σ ≤ ENNReal.ofReal (√(4 * Real.pi)) * eLpNorm h 2 volume := by
    have h3 := ENNReal.lintegral_mul_norm_pow_le (μ := σ) (f := E) (g := fun _ => 1)
      hE.aemeasurable aemeasurable_const (p := 1/2) (q := 1/2) (by norm_num) (by norm_num)
        (by norm_num)
    simp only [ENNReal.one_rpow,mul_one,lintegral_one] at h3
    refine h3.trans ?_
    rw [mul_comm,Angular.sphere_mass_ennreal,ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by norm_num),← Real.sqrt_eq_rpow]
    refine mul_le_mul' le_rfl ?_
    calc _ ≤ (eLpNorm h 2 volume ^ 2) ^ (1/2 : ℝ) := ENNReal.rpow_le_rpow hE2 (by norm_num)
      _ = _ := root_square _
  rw [Finset.sum_congr rfl fun j hj => (h1 j hj).2,← integral_finsetSum _ fun j hj => (h1 j hj).1]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have h4 : ∀ᵐ ω ∂σ, ‖∑ j ∈ Finset.range (n+1), ∫ x, X.rayWave j (shellPart h j) x ω *
      (z x ω : ℂ) * conj (G j x) ∂X.dV₀‖ₑ ≤ K₁ * E ω ^ (1/2 : ℝ) * P := by
    have h5 : ∀ᵐ ω ∂σ, ∀ j ∈ Finset.range (n+1), MemLp (rayPart (shellPart h j) ω) 2
        (volume.restrict (Ico ((2:ℝ)^j) (2^(j+1)))) :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ => rayPart_memLp (dj j)
    exact h5.mono fun ω hω => hL ω (fun j => rayPart (shellPart h j) ω) hω
  refine (lintegral_mono_ae h4).trans ?_
  rw [lintegral_mul_const _ ((hE.pow_const _).const_mul _),lintegral_const_mul _ (hE.pow_const _)]
  exact mul_le_mul' (mul_le_mul' le_rfl h2) le_rfl

end SignedPrefix

end Curvature.Aggregation
