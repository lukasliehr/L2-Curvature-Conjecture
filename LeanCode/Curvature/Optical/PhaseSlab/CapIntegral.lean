import Curvature.Optical.PhaseSlab.SpectralCap

/-!
# The cap integral of a datum

Definition `st:angular:cap-def`, the integral at one point of the slab. The amplitude is a Borel
function on the cap with values in a complex fibre and the datum is a Borel representative which
vanishes off the spectral set. Hölder's inequality on the spectral set and polar substitution bound
the absolute integral by the supremum of the amplitude, the square root of the spectral volume and
the norm of the datum. The value depends only on the class of the datum.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab.SpectralCap

open Angular (Space Sphere σ)
open Coarea.Polar (radial weight)

variable (K : SpectralCap)

/-! ### Cap data and their Borel representatives -/

/-- Cap data, the classes which vanish almost everywhere off the spectral set. -/
def data : Submodule ℂ (Lp ℂ 2 (volume : Measure Space)) where
  carrier := {h | ∀ᵐ ξ, ξ ∉ K.spectrum → h ξ = 0}
  add_mem' {f g} hf hg := by
    filter_upwards [hf,hg,Lp.coeFn_add f g] with ξ h1 h2 h3 hξ
    rw [h3,Pi.add_apply,h1 hξ,h2 hξ,add_zero]
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Space)] with ξ h1 _ using h1
  smul_mem' c f hf := by
    filter_upwards [hf,Lp.coeFn_smul c f] with ξ h1 h2 hξ
    rw [h2,Pi.smul_apply,h1 hξ,smul_zero]

theorem mem_data {h : Lp ℂ 2 (volume : Measure Space)} :
    h ∈ K.data ↔ ∀ᵐ ξ, ξ ∉ K.spectrum → h ξ = 0 := Iff.rfl

/-- The cap data are the kernel of the restriction to the complement of the spectral set. -/
theorem mem_data_iff {h : Lp ℂ 2 (volume : Measure Space)} :
    h ∈ K.data ↔ LpToLpRestrictCLM Space ℂ ℂ volume 2 K.spectrumᶜ h = 0 := by
  have h0 : h ∈ K.data ↔ ∀ᵐ ξ ∂volume.restrict K.spectrumᶜ, h ξ = 0 :=
    (ae_restrict_iff' K.spectrum_measurable.compl).symm
  rw [h0,Lp.eq_zero_iff_ae_eq_zero]
  have h1 := LpToLpRestrictCLM_coeFn ℂ (μ := volume) (p := 2) K.spectrumᶜ h
  constructor <;> intro h2 <;> filter_upwards [h1,h2] with ξ h3 h4
  · rw [h3,h4]; rfl
  · rw [← h3,h4]; rfl

theorem data_closed : IsClosed (K.data : Set (Lp ℂ 2 (volume : Measure Space))) := by
  have h : (K.data : Set (Lp ℂ 2 (volume : Measure Space))) =
      (LpToLpRestrictCLM Space ℂ ℂ volume 2 K.spectrumᶜ) ⁻¹' {0} :=
    Set.ext fun h => K.mem_data_iff
  rw [h]
  exact isClosed_singleton.preimage (LpToLpRestrictCLM Space ℂ ℂ volume 2 K.spectrumᶜ).continuous

/-- A Borel representative of the datum which is zero off the spectral set. -/
structure Represents (h : K.data) (f : Space → ℂ) : Prop where
  borel : Measurable f
  ae_eq : f =ᵐ[volume] ((h : Lp ℂ 2 (volume : Measure Space)) : Space → ℂ)
  off : ∀ ξ ∉ K.spectrum, f ξ = 0

theorem exists_representative (h : K.data) : ∃ f, K.Represents h f := by
  obtain ⟨g,hg,he⟩ := exists_measurable_representative
    (Lp.aestronglyMeasurable (h : Lp ℂ 2 (volume : Measure Space))).aemeasurable.nullMeasurable
  refine ⟨K.spectrum.indicator g,hg.indicator K.spectrum_measurable,?_,
    fun ξ hξ => indicator_of_notMem hξ g⟩
  filter_upwards [he,h.2] with ξ h1 h2
  by_cases hξ : ξ ∈ K.spectrum
  · rw [indicator_of_mem hξ,h1]
  · rw [indicator_of_notMem hξ,h2 hξ]

variable {K} {h : K.data} {f f' : Space → ℂ}

theorem Represents.unique (H : K.Represents h f) (H' : K.Represents h f') : f =ᵐ[volume] f' :=
  H.ae_eq.trans H'.ae_eq.symm

theorem Represents.memLp (H : K.Represents h f) : MemLp f 2 volume :=
  (Lp.memLp (h : Lp ℂ 2 (volume : Measure Space))).ae_eq H.ae_eq.symm

theorem Represents.norm (H : K.Represents h f) : eLpNorm f 2 volume = ‖h‖ₑ :=
  (eLpNorm_congr_ae H.ae_eq).trans (Lp.enorm_def _).symm

/-- `∫ |h| dξ ≤ m^{1/2} ‖h‖`. -/
theorem Represents.mean (H : K.Represents h f) :
    ∫⁻ ξ, ‖f ξ‖ₑ ≤ ENNReal.ofReal (√K.mass * ‖h‖) := by
  have h1 : ∫⁻ ξ, ‖f ξ‖ₑ = ∫⁻ ξ in K.spectrum, ‖f ξ‖ₑ :=
    (setLIntegral_eq_of_support_subset fun ξ hξ => by
      by_contra h2
      exact hξ (by simp [H.off ξ h2])).symm
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K.spectrum)
    (one_le_two : (1:ℝ≥0∞) ≤ 2) H.borel.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm,Measure.restrict_apply_univ,K.volume_spectrum] at h2
  have h3 : ENNReal.ofReal K.mass ^ (1/(1:ℝ≥0∞).toReal - 1/(2:ℝ≥0∞).toReal) =
      ENNReal.ofReal √K.mass := by
    rw [ENNReal.ofReal_rpow_of_pos K.mass_pos,Real.sqrt_eq_rpow]
    norm_num
  rw [h1]
  refine h2.trans ?_
  rw [h3,ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_comm,ofReal_norm,← H.norm]
  gcongr
  exact Measure.restrict_le_self

/-! ### Rays -/

/-- A property which holds almost everywhere holds almost everywhere on almost every ray. -/
theorem ray_ae {p : Space → Prop} (hp : MeasurableSet {x | p x}) (h : ∀ᵐ x, p x) :
    ∀ᵐ ω : Sphere ∂σ, ∀ᵐ r ∂radial, p (r • ω.val) := by
  have hm : Measurable ({x | p x}ᶜ.indicator (1 : Space → ℝ≥0∞)) :=
    measurable_one.indicator hp.compl
  have h0 : ∫⁻ x, {x | p x}ᶜ.indicator (1 : Space → ℝ≥0∞) x = 0 := by
    rw [lintegral_indicator_one hp.compl]
    exact h
  rw [(Coarea.Polar.polar_nonneg hm).2.1,
    lintegral_eq_zero_iff (Coarea.Polar.polar_nonneg hm).2.2.2] at h0
  filter_upwards [h0] with ω h1
  have h2 := (lintegral_eq_zero_iff ((Coarea.Polar.measurable_weight hm).comp
    measurable_prodMk_right)).mp h1
  filter_upwards [h2,ae_restrict_mem measurableSet_Ioi] with r h3 hr
  by_contra h4
  have h5 : ENNReal.ofReal (r^2) * {x | p x}ᶜ.indicator (1 : Space → ℝ≥0∞) (r • (ω : Space)) = 0 :=
    h3
  rw [indicator_of_mem (show r • (ω : Space) ∈ {x | p x}ᶜ from h4),Pi.one_apply,mul_one,
    ENNReal.ofReal_eq_zero] at h5
  exact absurd h5 (not_le.mpr (by have : 0 < r := hr; positivity))

/-! ### The integral -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The scalar integrand `e^{iλu(ω)} h(λω) λ²`. -/
def density (φ : Sphere → ℝ) (f : Space → ℂ) (ω : Sphere) (r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑(r * φ ω)) * (f (r • (ω : Space)) * (r:ℂ)^2)

variable (K) in
/-- The cap integral `∫_Ω ∫_0^∞ e^{iλu(ω)} a(ω) h(λω) λ² dλ dω` with values in the fibre. -/
def integral (φ : Sphere → ℝ) (a : Sphere → V) (f : Space → ℂ) : V :=
  ∫ ω in K.cap, ∫ r, density φ f ω r • a ω ∂radial ∂σ

theorem density_norm (φ : Sphere → ℝ) (f : Space → ℂ) (ω : Sphere) (r : ℝ) :
    ‖density φ f ω r‖ₑ = weight (fun x => ‖f x‖ₑ) (r,ω) := by
  rw [density,enorm_mul,enorm_mul,weight,mul_comm _ (‖((r:ℂ)^2)‖ₑ)]
  have h1 : ‖Complex.exp (Complex.I * ↑(r * φ ω))‖ₑ = 1 := by
    rw [← ofReal_norm,Complex.norm_exp_I_mul_ofReal,ENNReal.ofReal_one]
  have h2 : ‖((r:ℂ)^2)‖ₑ = ENNReal.ofReal (r^2) := by
    rw [← ofReal_norm,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [h1,h2,one_mul]

theorem density_borel {φ : Sphere → ℝ} (hφ : Measurable φ) {f : Space → ℂ} (hf : Measurable f) :
    Measurable (Function.uncurry (density φ f)) := by
  have h1 : Measurable fun z : Sphere × ℝ => z.2 • (z.1 : Space) :=
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable
  have h2 : Measurable fun z : Sphere × ℝ => Complex.I * ((z.2 * φ z.1 : ℝ) : ℂ) :=
    (Complex.measurable_ofReal.comp (measurable_snd.mul (hφ.comp measurable_fst))).const_mul _
  exact (Complex.measurable_exp.comp h2).mul
    ((hf.comp h1).mul ((Complex.measurable_ofReal.comp measurable_snd).pow_const 2))

variable {φ : Sphere → ℝ} {a : Sphere → V} {M : ℝ}

theorem integrand_measurable (hφ : Measurable φ)
    (ha : AEStronglyMeasurable a (σ.restrict K.cap)) (hf : Measurable f) :
    AEStronglyMeasurable (fun z : Sphere × ℝ => density φ f z.1 z.2 • a z.1)
      ((σ.restrict K.cap).prod radial) :=
  (density_borel hφ hf).aestronglyMeasurable.smul ha.comp_fst

/-- The absolute integral is at most `M m^{1/2} ‖h‖`. -/
theorem Represents.absolute (H : K.Represents h f) (hφ : Measurable φ)
    (ha : AEStronglyMeasurable a (σ.restrict K.cap)) (hM : ∀ ω ∈ K.cap, ‖a ω‖ ≤ M) :
    ∫⁻ z, ‖density φ f z.1 z.2 • a z.1‖ₑ ∂((σ.restrict K.cap).prod radial) ≤
      ENNReal.ofReal (M * (√K.mass * ‖h‖)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ K.center_mem)
  have hm := Coarea.Polar.polar_nonneg H.borel.enorm
  rw [lintegral_prod _ (integrand_measurable hφ ha H.borel).enorm]
  calc ∫⁻ ω in K.cap, ∫⁻ r, ‖density φ f ω r • a ω‖ₑ ∂radial ∂σ
      ≤ ∫⁻ ω in K.cap, ENNReal.ofReal M * ∫⁻ r, weight (fun x => ‖f x‖ₑ) (r,ω) ∂radial ∂σ := by
        refine setLIntegral_mono' K.cap_measurable fun ω hω => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun r => ?_
        rw [enorm_smul,density_norm,mul_comm]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hM ω hω)
    _ ≤ ENNReal.ofReal M * ∫⁻ ω, ∫⁻ r, weight (fun x => ‖f x‖ₑ) (r,ω) ∂radial ∂σ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact Measure.restrict_le_self
    _ ≤ ENNReal.ofReal (M * (√K.mass * ‖h‖)) := by
        rw [← hm.2.1,ENNReal.ofReal_mul hM0]
        gcongr
        exact H.mean

theorem Represents.integrable (H : K.Represents h f) (hφ : Measurable φ)
    (ha : AEStronglyMeasurable a (σ.restrict K.cap)) (hM : ∀ ω ∈ K.cap, ‖a ω‖ ≤ M) :
    Integrable (fun z : Sphere × ℝ => density φ f z.1 z.2 • a z.1)
      ((σ.restrict K.cap).prod radial) :=
  ⟨integrand_measurable hφ ha H.borel,
    hasFiniteIntegral_iff_enorm.mpr ((H.absolute hφ ha hM).trans_lt ENNReal.ofReal_lt_top)⟩

/-- The iterated integral is the integral over the product. The radial integrand is integrable at
almost every angle, and the radial integral is zero at the remaining angles. -/
theorem Represents.fubini (H : K.Represents h f) (hφ : Measurable φ)
    (ha : AEStronglyMeasurable a (σ.restrict K.cap)) (hM : ∀ ω ∈ K.cap, ‖a ω‖ ≤ M) :
    K.integral φ a f =
        ∫ z, density φ f z.1 z.2 • a z.1 ∂((σ.restrict K.cap).prod radial) ∧
      (∀ᵐ ω ∂σ.restrict K.cap, Integrable (fun r => density φ f ω r • a ω) radial) ∧
      ∀ ω, ¬Integrable (fun r => density φ f ω r • a ω) radial →
        ∫ r, density φ f ω r • a ω ∂radial = 0 :=
  ⟨(integral_prod _ (H.integrable hφ ha hM)).symm,(H.integrable hφ ha hM).prod_right_ae,
    fun _ h => integral_undef h⟩

/-- `|A_a h| ≤ M m^{1/2} ‖h‖`. -/
theorem Represents.integral_norm (H : K.Represents h f) (hφ : Measurable φ)
    (ha : AEStronglyMeasurable a (σ.restrict K.cap)) (hM : ∀ ω ∈ K.cap, ‖a ω‖ ≤ M) :
    ‖K.integral φ a f‖ ≤ M * (√K.mass * ‖h‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ K.center_mem)
  rw [(H.fubini hφ ha hM).1]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  simpa only [ofReal_norm] using H.absolute hφ ha hM

/-- The integral depends only on the class of the datum. -/
theorem Represents.integral_unique (H : K.Represents h f) (H' : K.Represents h f')
    (φ : Sphere → ℝ) (a : Sphere → V) : K.integral φ a f = K.integral φ a f' := by
  refine integral_congr_ae ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [ray_ae (measurableSet_eq_fun H.borel H'.borel) (H.unique H')] with ω h1
  refine integral_congr_ae ?_
  filter_upwards [h1] with r h2
  simp only [density,h2]

/-- A continuous linear map of the fibre commutes with the cap integral. -/
theorem Represents.integral_map {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace V] [CompleteSpace X] (H : K.Represents h f) (hφ : Measurable φ)
    (ha : AEStronglyMeasurable a (σ.restrict K.cap)) (hM : ∀ ω ∈ K.cap, ‖a ω‖ ≤ M)
    (T : V →L[ℂ] X) : T (K.integral φ a f) = K.integral φ (fun ω => T (a ω)) f := by
  have hi := H.integrable hφ ha hM
  have h1 : Integrable (fun z : Sphere × ℝ => density φ f z.1 z.2 • T (a z.1))
      ((σ.restrict K.cap).prod radial) :=
    (T.integrable_comp hi).congr (.of_forall fun z => T.map_smul _ _)
  rw [(H.fubini hφ ha hM).1,← T.integral_comp_comm hi,integral,← integral_prod _ h1]
  exact integral_congr_ae (.of_forall fun z => T.map_smul _ _)

/-- The bound in a Hermitian length `|v| = ‖T v‖` of a finite-dimensional fibre. -/
theorem Represents.length_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ V] [CompleteSpace X] (H : K.Represents h f) (hφ : Measurable φ)
    (ha : AEStronglyMeasurable a (σ.restrict K.cap)) {T : V →L[ℂ] X} (hT : Function.Injective T)
    (hM : ∀ ω ∈ K.cap, ‖T (a ω)‖ ≤ M) : ‖T (K.integral φ a f)‖ ≤ M * (√K.mass * ‖h‖) := by
  letI := FiniteDimensional.complete ℂ V
  obtain ⟨C,-,hC⟩ := (LinearMap.injective_iff_antilipschitz (T : V →ₗ[ℂ] X)).mp hT
  have h1 (ω) (hω : ω ∈ K.cap) : ‖a ω‖ ≤ C * M := by
    have h2 := hC.le_mul_dist (a ω) 0
    rw [map_zero,dist_zero_right,dist_zero_right] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hM ω hω) C.2)
  rw [H.integral_map hφ ha h1 T]
  exact H.integral_norm hφ (T.continuous.comp_aestronglyMeasurable ha) hM

/-! ### The operator on classes -/

variable (K) in
/-- The cap operator on classes, defined by any Borel representative. -/
def operator (φ : Sphere → ℝ) (a : Sphere → V) (h : K.data) : V :=
  K.integral φ a (K.exists_representative h).choose

theorem Represents.operator_eq (H : K.Represents h f) (φ : Sphere → ℝ) (a : Sphere → V) :
    K.operator φ a h = K.integral φ a f :=
  (K.exists_representative h).choose_spec.integral_unique H φ a

theorem Represents.add {g : K.data} {k : Space → ℂ} (H : K.Represents h f)
    (H' : K.Represents g k) : K.Represents (h + g) (f + k) where
  borel := H.borel.add H'.borel
  ae_eq := (H.ae_eq.add H'.ae_eq).trans (Lp.coeFn_add _ _).symm
  off ξ hξ := by rw [Pi.add_apply,H.off ξ hξ,H'.off ξ hξ,add_zero]

theorem Represents.smul (H : K.Represents h f) (c : ℂ) : K.Represents (c • h) (c • f) where
  borel := H.borel.const_smul c
  ae_eq := (H.ae_eq.const_smul c).trans (Lp.coeFn_smul c _).symm
  off ξ hξ := by rw [Pi.smul_apply,H.off ξ hξ,smul_zero]

/-- The cap operator is linear in the datum. -/
theorem operator_linear (hφ : Measurable φ) (ha : AEStronglyMeasurable a (σ.restrict K.cap))
    (hM : ∀ ω ∈ K.cap, ‖a ω‖ ≤ M) (c : ℂ) (h g : K.data) :
    K.operator φ a (c • h + g) = c • K.operator φ a h + K.operator φ a g := by
  obtain ⟨f,H⟩ := K.exists_representative h
  obtain ⟨k,H'⟩ := K.exists_representative g
  have h1 := (H.smul c).add H'
  have h2 := (H.integrable hφ ha hM).smul c
  rw [h1.operator_eq,H.operator_eq,H'.operator_eq,(h1.fubini hφ ha hM).1,(H.fubini hφ ha hM).1,
    (H'.fubini hφ ha hM).1,← integral_smul]
  refine Eq.trans ?_ (integral_add h2 (H'.integrable hφ ha hM))
  refine integral_congr_ae (.of_forall fun z => ?_)
  change density φ (c • f + k) z.1 z.2 • a z.1 =
    c • density φ f z.1 z.2 • a z.1 + density φ k z.1 z.2 • a z.1
  rw [smul_smul,← add_smul]
  congr 1
  simp only [density,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-! ### Dependence on a parameter -/

/-- The cap integral is Borel in a parameter if the phase and the amplitude are jointly Borel. -/
theorem integral_borel {Y : Type*} [MeasurableSpace Y] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] {φ : Y → Sphere → ℝ}
    (hφ : Measurable (Function.uncurry φ)) {a : Y → Sphere → V}
    (ha : Measurable fun z : Y × K.cap => a z.1 z.2) (hf : Measurable f) :
    Measurable fun y => K.integral (φ y) (a y) f := by
  classical
  let F (z : Y × Sphere) : V := if z.2 ∈ K.cap then a z.1 z.2 else 0
  have hs : MeasurableSet {z : Y × Sphere | z.2 ∈ K.cap} := measurable_snd K.cap_measurable
  have hF : Measurable F := by
    refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
    · have h1 : Measurable fun z : {z : Y × Sphere | z.2 ∈ K.cap} =>
          ((z.1.1,⟨z.1.2,z.2⟩) : Y × K.cap) :=
        (measurable_fst.comp measurable_subtype_coe).prodMk
          (Measurable.subtype_mk (measurable_snd.comp measurable_subtype_coe))
      have h2 : {z : Y × Sphere | z.2 ∈ K.cap}.restrict F =
          (fun z : Y × K.cap => a z.1 z.2) ∘ fun z => (z.1.1,⟨z.1.2,z.2⟩) :=
        funext fun z => if_pos z.2
      rw [h2]
      exact ha.comp h1
    · have h2 : {z : Y × Sphere | z.2 ∈ K.cap}ᶜ.restrict F = fun _ => 0 :=
        funext fun z => if_neg z.2
      rw [h2]
      exact measurable_const
  have h2 : Measurable fun z : (Y × Sphere) × ℝ => density (φ z.1.1) f z.1.2 z.2 := by
    have h3 : Measurable fun z : (Y × Sphere) × ℝ => z.2 • (z.1.2 : Space) :=
      measurable_snd.smul (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))
    have h4 : Measurable fun z : (Y × Sphere) × ℝ => Complex.I * ((z.2 * φ z.1.1 z.1.2 : ℝ) : ℂ) :=
      (Complex.measurable_ofReal.comp (measurable_snd.mul (hφ.comp measurable_fst))).const_mul _
    exact (Complex.measurable_exp.comp h4).mul
      ((hf.comp h3).mul ((Complex.measurable_ofReal.comp measurable_snd).pow_const 2))
  have h5 : StronglyMeasurable fun z : (Y × Sphere) × ℝ =>
      density (φ z.1.1) f z.1.2 z.2 • F z.1 :=
    (h2.smul (hF.comp measurable_fst)).stronglyMeasurable
  have h6 := ((h5.integral_prod_right' (ν := radial)).integral_prod_right'
    (ν := σ.restrict K.cap)).measurable
  have h7 : (fun y => K.integral (φ y) (a y) f) = fun y =>
      ∫ ω in K.cap, ∫ r, density (φ y) f ω r • F (y,ω) ∂radial ∂σ := funext fun y =>
    setIntegral_congr_fun K.cap_measurable fun ω hω => by simp only [F,if_pos hω]
  rw [h7]
  exact h6

end Curvature.Optical.PhaseSlab.SpectralCap
