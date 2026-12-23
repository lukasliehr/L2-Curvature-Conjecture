import Curvature.Aggregation.SpectralData

/-!
# The synthesis at one point

Definition `st:gp1-s136:spectral`, the two integrals at one point of a slab. The phase and the
amplitude are Borel functions of the angle and the amplitude takes values in a complex normed
space and is bounded. Both integrals converge absolutely with the bound `sup |a| ‖h‖₁`. Polar
substitution and Fubini's theorem give their equality. The value depends only on the class of the
datum and it is a Borel function of a parameter.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Aggregation.Spectral

open Angular (Space Sphere σ)
open Coarea.Polar (radial weight polar_nonneg)
open Initial.Differentiate (unit unit_apply unit_measurable)
open TransportCap.Datum (ray_norm unit_ray)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Polar substitution for an absolutely integrable function with values in a normed space, with the
radial integral inside. -/
theorem integral_rays {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {G : Space → X}
    (hG : StronglyMeasurable G) (hi : Integrable G volume) :
    ∫ ξ, G ξ = ∫ ω : Sphere, ∫ r in Ioi (0:ℝ), r ^ 2 • G (r • (ω : Space)) ∂volume ∂σ := by
  have hp : Integrable (fun z : ℝ × Sphere => z.1 ^ 2 • G (z.1 • (z.2 : Space)))
      (radial.prod σ) := by
    have h1 : Measurable fun z : ℝ × Sphere => z.1 • (z.2 : Space) :=
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable
    refine ⟨((measurable_fst.pow_const 2).stronglyMeasurable.smul
      (hG.comp_measurable h1)).aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have h2 := hasFiniteIntegral_iff_enorm.mp hi.2
    rw [Coarea.Polar.lintegral_weight hG.enorm] at h2
    simpa only [enorm_smul,Real.enorm_of_nonneg (sq_nonneg _),weight] using h2
  have h3 : ∫ ξ, G ξ = ∫ r, ∫ ω : Sphere, r ^ 2 • G (r • (ω : Space)) ∂σ ∂radial := by
    rw [integral_polar_three hi]
    exact integral_congr_ae (.of_forall fun r => (integral_smul _ _).symm)
  rw [h3,integral_integral_swap hp]

open Classical in
/-- The frequency integrand `e^{i|ξ|φ(ξ/|ξ|)} a(ξ/|ξ|) h(ξ)`, with the value zero at `ξ = 0`. -/
def integrand (φ : Sphere → ℝ) (a : Sphere → V) (h : Space → ℂ) (ξ : Space) : V :=
  if ξ = 0 then 0 else
    (Complex.exp (Complex.I * ↑(‖ξ‖ * φ (unit ξ))) * h ξ) • a (unit ξ)

/-- The synthesis at one point, `∫ e^{i|ξ|φ(ξ/|ξ|)} a(ξ/|ξ|) h(ξ) dξ`. -/
def synthesis (φ : Sphere → ℝ) (a : Sphere → V) (h : Space → ℂ) : V := ∫ ξ, integrand φ a h ξ

theorem integrand_origin (φ : Sphere → ℝ) (a : Sphere → V) (h : Space → ℂ) :
    integrand φ a h 0 = 0 := if_pos rfl

theorem integrand_apply (φ : Sphere → ℝ) (a : Sphere → V) (h : Space → ℂ) {ξ : Space}
    (hξ : ξ ≠ 0) : integrand φ a h ξ =
      (Complex.exp (Complex.I * ↑(‖ξ‖ * φ (unit ξ))) * h ξ) • a (unit ξ) := if_neg hξ

theorem integrand_ray (φ : Sphere → ℝ) (a : Sphere → V) (h : Space → ℂ) (ω : Sphere) {r : ℝ}
    (hr : 0 < r) : integrand φ a h (r • (ω : Space)) =
      (Complex.exp (Complex.I * ↑(r * φ ω)) * h (r • (ω : Space))) • a ω := by
  have h0 : r • (ω : Space) ≠ 0 := norm_pos_iff.mp ((ray_norm ω hr).symm ▸ hr)
  rw [integrand_apply φ a h h0,unit_ray ω hr,ray_norm ω hr]

theorem phase_norm (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

theorem integrand_norm (φ : Sphere → ℝ) (a : Sphere → V) (h : Space → ℂ) (ξ : Space) :
    ‖integrand φ a h ξ‖ ≤ ‖a (unit ξ)‖ * ‖h ξ‖ := by
  by_cases hξ : ξ = 0
  · rw [hξ,integrand_origin,norm_zero]
    positivity
  · rw [integrand_apply φ a h hξ,norm_smul,norm_mul,phase_norm,one_mul,mul_comm]

variable {φ : Sphere → ℝ} {a b : Sphere → V} {h g : Space → ℂ} {E : Set Space} {C : ℝ}

theorem integrand_measurable (hφ : Measurable φ) (ha : StronglyMeasurable a) (hh : Measurable h) :
    StronglyMeasurable (integrand φ a h) := by
  have h1 : Measurable fun ξ : Space => Complex.exp (Complex.I * ↑(‖ξ‖ * φ (unit ξ))) * h ξ :=
    (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_norm.mul (hφ.comp unit_measurable))))).mul hh
  classical
  exact StronglyMeasurable.ite (measurableSet_singleton (0:Space)) stronglyMeasurable_const
    (h1.stronglyMeasurable.smul (ha.comp_measurable unit_measurable))

theorem real_smul (x : ℝ) (z : ℂ) (v : V) : x ^ 2 • (z • v) = (z * (x:ℂ) ^ 2) • v := by
  rw [mul_comm,mul_smul,← Complex.ofReal_pow,Complex.coe_smul]

/-- Polar substitution for the frequency integrand on almost every ray. -/
theorem ray_transform [CompleteSpace V] (φ : Sphere → ℝ) (a : Sphere → V) {ω : Sphere}
    (hω : ω ∉ exceptional h) :
    ∫ r in Ioi (0:ℝ), r ^ 2 • integrand φ a h (r • (ω : Space)) = F h (φ ω) ω • a ω := by
  rw [F_apply hω,← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change r ^ 2 • integrand φ a h (r • (ω : Space)) =
    (Complex.exp (Complex.I * ↑(r * φ ω)) * h (r • (ω : Space)) * (r:ℂ) ^ 2) • a ω
  rw [integrand_ray φ a h ω hr,real_smul]

namespace Datum

variable (d : Datum E h) (hE : Support E) (hφ : Measurable φ) (ha : StronglyMeasurable a)
    (hC : ∀ ω, ‖a ω‖ ≤ C)

include hC in
/-- The absolute frequency integral is at most `C ‖h‖₁`. -/
theorem absolute (h : Space → ℂ) (φ : Sphere → ℝ) :
    ∫⁻ ξ, ‖integrand φ a h ξ‖ₑ ≤ ENNReal.ofReal C * ∫⁻ ξ, ‖h ξ‖ₑ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul ((norm_nonneg _).trans (hC (unit ξ)))]
  exact ENNReal.ofReal_le_ofReal ((integrand_norm φ a h ξ).trans
    (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))

include hC in
/-- The absolute angular integral has the same bound. -/
theorem absolute_angular (d : Datum E h) (hE : Support E) (φ : Sphere → ℝ) :
    ∫⁻ ω, ‖F h (φ ω) ω • a ω‖ₑ ∂σ ≤ ENNReal.ofReal C * ∫⁻ ξ, ‖h ξ‖ₑ := by
  have h1 (ω : Sphere) : ‖F h (φ ω) ω • a ω‖ₑ ≤ ENNReal.ofReal C * J h ω := by
    have h2 : ‖a ω‖ₑ ≤ ENNReal.ofReal C := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC ω)
    rw [enorm_smul,mul_comm]
    exact mul_le_mul' h2 (F_le h (φ ω) ω)
  rw [← d.J_total hE,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono h1

include d hE

theorem finite_mean : ∫⁻ ξ, ‖h ξ‖ₑ < ⊤ := hasFiniteIntegral_iff_enorm.mp (d.integrable hE).2

include hφ ha hC

/-- The frequency integral converges absolutely. -/
theorem integrand_integrable : Integrable (integrand φ a h) volume := by
  have h1 := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) (d.finite_mean hE)
  exact ⟨(integrand_measurable hφ ha d.borel).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ((absolute hC h φ).trans_lt h1)⟩

/-- The angular integral converges absolutely. -/
theorem angular_integrable : Integrable (fun ω => F h (φ ω) ω • a ω) σ := by
  have h1 : Measurable fun ω => F h (φ ω) ω :=
    Measurable.comp (g := fun z : ℝ × Sphere => F h z.1 z.2) (f := fun ω => (φ ω,ω))
      (d.F_borel hE) (hφ.prodMk measurable_id)
  have h2 := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) (d.finite_mean hE)
  have h3 : ∫⁻ ω, ‖F h (φ ω) ω • a ω‖ₑ ∂σ < ⊤ := (absolute_angular hC d hE φ).trans_lt h2
  have h4 : StronglyMeasurable fun ω => F h (φ ω) ω • a ω := h1.stronglyMeasurable.smul ha
  exact ⟨h4.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr h3⟩

/-- The two formulas for the synthesis agree. -/
theorem synthesis_angular [CompleteSpace V] : synthesis φ a h = ∫ ω, F h (φ ω) ω • a ω ∂σ := by
  rw [synthesis,integral_rays (integrand_measurable hφ ha d.borel)
    (d.integrand_integrable hE hφ ha hC)]
  refine integral_congr_ae ?_
  have h4 : ∀ᵐ ω ∂σ, ω ∉ exceptional h := (d.plancherel hE).good
  filter_upwards [h4] with ω hω
  exact ray_transform φ a hω

omit d hE hφ ha hC
include hC in
/-- The length of the value is at most `C |E|^{1/2} ‖h‖₂`. -/
theorem synthesis_norm (d : Datum E h) (φ : Sphere → ℝ) : ‖synthesis φ a h‖ₑ ≤
    ENNReal.ofReal C * (volume E ^ (1/2 : ℝ) * eLpNorm h 2 volume) :=
  (enorm_integral_le_lintegral_enorm _).trans ((absolute hC h φ).trans (by gcongr; exact d.mean))

end Datum

/-! ### Dependence on the datum, the amplitude and a parameter -/

/-- The frequency integral depends only on the class of the datum. -/
theorem synthesis_congr (φ : Sphere → ℝ) (a : Sphere → V) (he : h =ᵐ[volume] g) :
    synthesis φ a h = synthesis φ a g := by
  refine integral_congr_ae ?_
  filter_upwards [he] with ξ hξ
  rw [integrand,integrand,hξ]

/-- The angular integral depends only on the class of the datum. The null set of angles does not
depend on the phase. -/
theorem angular_congr {E' : Set Space} (d : Datum E h) (hE : Support E) (d' : Datum E' g)
    (he : h =ᵐ[volume] g) : ∀ᵐ ω ∂σ, ∀ (φ : Sphere → ℝ) (a : Sphere → V),
      F h (φ ω) ω • a ω = F g (φ ω) ω • a ω := by
  filter_upwards [(d.plancherel hE).profile_congr d'.borel he] with ω hω φ a
  exact congrArg (· • a ω) (hω (φ ω))

/-- A continuous linear map of the fibre acts on the amplitude. -/
theorem synthesis_map {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace V]
    [CompleteSpace X] (T : V →L[ℂ] X) (hi : Integrable (integrand φ a h) volume) :
    T (synthesis φ a h) = synthesis φ (fun ω => T (a ω)) h := by
  rw [synthesis,← T.integral_comp_comm hi]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp only [hξ,integrand_origin,map_zero]
  · simp only [integrand_apply _ _ h hξ,map_smul]

theorem synthesis_data (hh : Integrable (integrand φ a h) volume)
    (hg : Integrable (integrand φ a g) volume) (z w : ℂ) :
    synthesis φ a (z • h + w • g) = z • synthesis φ a h + w • synthesis φ a g := by
  have h1 : Integrable (fun ξ => z • integrand φ a h ξ) volume := hh.smul z
  have h2 : Integrable (fun ξ => w • integrand φ a g ξ) volume := hg.smul w
  rw [synthesis,synthesis,synthesis,← integral_smul,← integral_smul,← integral_add h1 h2]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp only [hξ,integrand_origin,smul_zero,add_zero]
  · simp only [integrand_apply _ _ _ hξ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_smul,
      ← add_smul]
    congr 1
    ring

theorem synthesis_amplitude (ha : Integrable (integrand φ a h) volume)
    (hb : Integrable (integrand φ b h) volume) (z w : ℂ) :
    synthesis φ (fun ω => z • a ω + w • b ω) h = z • synthesis φ a h + w • synthesis φ b h := by
  have h1 : Integrable (fun ξ => z • integrand φ a h ξ) volume := ha.smul z
  have h2 : Integrable (fun ξ => w • integrand φ b h ξ) volume := hb.smul w
  rw [synthesis,synthesis,synthesis,← integral_smul,← integral_smul,← integral_add h1 h2]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp only [hξ,integrand_origin,smul_zero,add_zero]
  · simp only [integrand_apply _ _ _ hξ,smul_add,smul_comm _ z,smul_comm _ w]

/-- If the phase and the amplitude are jointly Borel in a parameter and the angle, then the
synthesis is a Borel function of the parameter. -/
theorem synthesis_borel {Y : Type*} [MeasurableSpace Y] {φ : Y → Sphere → ℝ}
    (hφ : Measurable (Function.uncurry φ)) {a : Y → Sphere → V}
    (ha : StronglyMeasurable (Function.uncurry a)) (hh : Measurable h) :
    StronglyMeasurable fun y => synthesis (φ y) (a y) h := by
  have h0 : Measurable fun z : Y × Space => (z.1,unit z.2) :=
    measurable_fst.prodMk (unit_measurable.comp measurable_snd)
  have h1 : Measurable fun z : Y × Space =>
      Complex.exp (Complex.I * ↑(‖z.2‖ * φ z.1 (unit z.2))) * h z.2 :=
    (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_snd.norm.mul (hφ.comp h0))))).mul (hh.comp measurable_snd)
  have h2 : StronglyMeasurable fun z : Y × Space => integrand (φ z.1) (a z.1) h z.2 := by
    classical
    exact StronglyMeasurable.ite (measurable_snd (measurableSet_singleton (0:Space)))
      stronglyMeasurable_const (h1.stronglyMeasurable.smul (ha.comp_measurable h0))
  exact h2.integral_prod_right'

end Curvature.Aggregation.Spectral
