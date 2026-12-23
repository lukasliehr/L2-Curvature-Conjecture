import Curvature.Aggregation.SpectralPoint

/-!
# Synthesis of integrable data with a finite weighted square

Lemma `st:fm136-5:tensor-coarea`, the part at one point. The datum `g` is in `L¹(dξ)` with `|ξ|g`
in `L²(dξ)` and vanishes at the directions off a Borel set `E`. The amplitude is only needed on `E`.
Polar integration and the radial Plancherel lemma with multiplier one turn the frequency integral
into an angular integral over `E`, and the Cauchy--Schwarz inequality on `E` gives the square bound.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Aggregation.TensorCoarea

open Angular (Space Sphere σ)
open Spectral (F Datum Support annulus integrand synthesis exceptional integrand_apply
  integrand_origin integrand_norm integrand_measurable integral_rays ray_transform)
open Initial.Differentiate (unit)
open Initial.RadialPlancherel (Data input input_one weighted weighted_measurable)

/-- A Borel datum in `L¹(dξ)` with `|ξ|g` in `L²(dξ)` which vanishes at every nonzero frequency with
direction off `E`. The value at the origin is irrelevant. -/
structure Moment (E : Set Sphere) (g : Space → ℂ) : Prop where
  borel : Measurable g
  off : ∀ ξ, ξ ≠ 0 → unit ξ ∉ E → g ξ = 0
  first : Integrable g volume
  second : MemLp (fun ξ : Space => ‖ξ‖ • g ξ) 2 volume

/-- The norm `‖λg‖₂` with `λ = |ξ|`. -/
def moment (g : Space → ℂ) : ℝ≥0∞ := eLpNorm (fun ξ : Space => ‖ξ‖ • g ξ) 2 volume

/-- The Cauchy--Schwarz inequality against the constant function. -/
theorem lintegral_square_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) : (∫⁻ x, f x ∂μ)^2 ≤ μ univ * ∫⁻ x, f x^2 ∂μ := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (aemeasurable_const (b := (1:ℝ≥0∞))) hf
  simp only [Pi.mul_apply,one_mul,ENNReal.one_rpow,lintegral_one] at h1
  have h2 (x : ℝ≥0∞) : (x^(1/2:ℝ))^2 = x := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  refine (pow_le_pow_left' h1 2).trans_eq ?_
  rw [mul_pow,h2,h2]
  norm_num

namespace Moment

variable {E : Set Sphere} {g g' : Space → ℂ}

theorem input_ae (g : Space → ℂ) : input 1 g =ᵐ[volume] g :=
  (Measure.ae_ne volume (0:Space)).mono fun _ hξ => input_one g hξ

/-- The hypotheses of the radial Plancherel lemma with multiplier one. -/
theorem data (d : Moment E g) : Data 1 g := by
  refine ⟨measurable_const,d.borel,d.first.congr (input_ae g).symm,d.second.ae_eq ?_⟩
  filter_upwards [input_ae g] with ξ hξ
  rw [weighted,hξ]

/-- A change of the representative which keeps the support. -/
theorem congr (d : Moment E g) (hg : Measurable g') (he : g =ᵐ[volume] g')
    (ho : ∀ ξ, ξ ≠ 0 → unit ξ ∉ E → g' ξ = 0) : Moment E g' :=
  ⟨hg,ho,d.first.congr he,d.second.ae_eq (he.mono fun ξ hξ => by simp only [hξ])⟩

theorem moment_lt (d : Moment E g) : moment g < ⊤ := d.second.2

theorem F_borel (d : Moment E g) : Measurable fun z : ℝ × Sphere => F g z.1 z.2 :=
  d.data.measurable

/-- The radial identity for the angular set. The transform vanishes at the directions off `E`. -/
theorem F_total (d : Moment E g) :
    ∫⁻ ω in E, (∫⁻ v, ‖F g v ω‖ₑ^2) ∂σ ≤ ENNReal.ofReal (2*π) * moment g^2 := by
  refine (setLIntegral_le_lintegral _ _).trans (d.data.identity.le.trans_eq ?_)
  rw [moment,Initial.RadialPlancherel.square]
  refine congrArg _ (lintegral_congr_ae ?_)
  filter_upwards [input_ae g] with ξ hξ
  rw [weighted,hξ]

/-- For two representatives the transforms agree at every level off one null set of angles. -/
theorem F_congr (d : Moment E g) (hg : Measurable g') (he : g =ᵐ[volume] g') :
    ∀ᵐ ω ∂σ, ∀ v, F g v ω = F g' v ω := d.data.profile_congr hg he

section Point

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : Sphere → ℝ} {a : Sphere → V}

/-- Only the amplitude on `E` enters the frequency integral. -/
theorem integrand_indicator (d : Moment E g) (φ : Sphere → ℝ) (a : Sphere → V) :
    integrand φ (E.indicator a) g = integrand φ a g := by
  funext ξ
  by_cases hξ : ξ = 0
  · rw [hξ,integrand_origin,integrand_origin]
  · rw [integrand_apply _ _ _ hξ,integrand_apply _ _ _ hξ]
    by_cases hE : unit ξ ∈ E
    · rw [indicator_of_mem hE]
    · rw [d.off ξ hξ hE,mul_zero,zero_smul,zero_smul]

theorem synthesis_indicator (d : Moment E g) (φ : Sphere → ℝ) (a : Sphere → V) :
    synthesis φ (E.indicator a) g = synthesis φ a g :=
  congrArg (fun f : Space → V => ∫ ξ, f ξ) (d.integrand_indicator φ a)

omit [NormedSpace ℂ V] in
theorem indicator_le {C : ℝ} (hC : ∀ ω ∈ E, ‖a ω‖ ≤ C) (ω : Sphere) :
    ‖E.indicator a ω‖ ≤ max C 0 := by
  by_cases h : ω ∈ E
  · rw [indicator_of_mem h]
    exact (hC ω h).trans (le_max_left _ _)
  · rw [indicator_of_notMem h,norm_zero]
    exact le_max_right _ _

/-- The absolute frequency integral is at most `sup_E |a| ‖g‖₁`. -/
theorem absolute (d : Moment E g) {C : ℝ} (hC : ∀ ω ∈ E, ‖a ω‖ ≤ C) :
    ∫⁻ ξ, ‖integrand φ a g ξ‖ₑ ≤ ENNReal.ofReal (max C 0) * ∫⁻ ξ, ‖g ξ‖ₑ := by
  rw [← d.integrand_indicator φ a]
  exact Datum.absolute (indicator_le hC) g φ

variable (d : Moment E g) (hφ : Measurable φ) (ha : StronglyMeasurable (E.indicator a))
    (hC : ∃ C, ∀ ω ∈ E, ‖a ω‖ ≤ C)
include d hφ ha hC

/-- The frequency integral converges absolutely. -/
theorem integrable : Integrable (integrand φ a g) volume := by
  obtain ⟨C,hC⟩ := hC
  rw [← d.integrand_indicator φ a]
  refine ⟨(integrand_measurable hφ ha d.borel).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ?_⟩
  exact (Datum.absolute (indicator_le hC) g φ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hasFiniteIntegral_iff_enorm.mp d.first.2))

/-- The angular formula `A_J g = ∫_E J_ω F_g(u_ω,ω) dω`. -/
theorem angular [CompleteSpace V] (hE : MeasurableSet E) :
    synthesis φ a g = ∫ ω in E, F g (φ ω) ω • a ω ∂σ := by
  have h1 := d.integrable hφ ha hC
  rw [← d.integrand_indicator φ a] at h1
  rw [← d.synthesis_indicator φ a,synthesis,
    integral_rays (integrand_measurable hφ ha d.borel) h1,← integral_indicator hE]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ ω ∂σ, ω ∉ exceptional g from d.data.good] with ω hω
  rw [ray_transform φ (E.indicator a) hω]
  by_cases h : ω ∈ E
  · rw [indicator_of_mem h,indicator_of_mem h]
  · rw [indicator_of_notMem h,indicator_of_notMem h,smul_zero]

/-- The angular Cauchy--Schwarz inequality at one point. -/
theorem point_square [CompleteSpace V] (hE : MeasurableSet E) :
    ‖synthesis φ a g‖ₑ^2 ≤ σ E * ∫⁻ ω in E, ‖a ω‖ₑ^2 * ‖F g (φ ω) ω‖ₑ^2 ∂σ := by
  have h1 : Measurable fun ω => F g (φ ω) ω :=
    Measurable.comp (g := fun z : ℝ × Sphere => F g z.1 z.2) (f := fun ω => (φ ω,ω))
      d.F_borel (hφ.prodMk measurable_id)
  have h2 : AEMeasurable (fun ω => ‖F g (φ ω) ω • a ω‖ₑ) (σ.restrict E) := by
    have h3 : Measurable fun ω => ‖F g (φ ω) ω‖ₑ * ‖E.indicator a ω‖ₑ :=
      h1.enorm.mul ha.enorm
    refine ⟨_,h3,?_⟩
    filter_upwards [ae_restrict_mem hE] with ω hω
    rw [indicator_of_mem hω,enorm_smul]
  rw [d.angular hφ ha hC hE]
  refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans
    ((lintegral_square_le h2).trans_eq ?_)
  rw [Measure.restrict_apply_univ]
  refine congrArg _ (lintegral_congr fun ω => ?_)
  rw [enorm_smul,mul_pow,mul_comm]

end Point

/-- The integral depends only on the class of the datum. -/
theorem synthesis_class {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : Sphere → ℝ)
    (a : Sphere → V) (he : g =ᵐ[volume] g') : synthesis φ a g = synthesis φ a g' :=
  Spectral.synthesis_congr φ a he

/-- Square integrable data on a compact set without the origin are moment data. -/
theorem of_datum {Q : Set Space} (hQ : Support Q) (d : Datum Q g)
    (ho : ∀ ξ, ξ ≠ 0 → unit ξ ∉ E → g ξ = 0) : Moment E g := by
  refine ⟨d.borel,ho,d.integrable hQ,(d.plancherel hQ).second.ae_eq ?_⟩
  filter_upwards [input_ae g] with ξ hξ
  rw [weighted,hξ]

/-- On the annulus `Λ/2 ≤ |ξ| ≤ 2Λ` one has `‖λg‖₂ ≤ 2Λ‖g‖₂`. -/
theorem moment_annulus {Λ : ℝ} (d : Datum (annulus Λ) g) :
    moment g ≤ ENNReal.ofReal (2*Λ) * eLpNorm g 2 volume := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun ξ => ?_) 2
  rw [norm_smul,norm_norm]
  by_cases hξ : ξ ∈ annulus Λ
  · exact mul_le_mul_of_nonneg_right hξ.2 (norm_nonneg _)
  · rw [d.off ξ hξ,norm_zero,mul_zero,mul_zero]

/-- The bound `‖g‖₁ ≤ |𝒜_Λ|^{1/2} ‖g‖₂` for data on the annulus. -/
theorem mean_annulus {Λ : ℝ} (d : Datum (annulus Λ) g) :
    ∫⁻ ξ, ‖g ξ‖ₑ ≤ volume (annulus Λ)^(1/2:ℝ) * eLpNorm g 2 volume := d.mean

/-- Every square integrable datum on the annulus with directions in `E` is admissible. -/
theorem of_annulus {Λ : ℝ} (hΛ : 0 < Λ) (d : Datum (annulus Λ) g)
    (ho : ∀ ξ, ξ ≠ 0 → unit ξ ∉ E → g ξ = 0) : Moment E g :=
  of_datum (Spectral.annulus_support hΛ) d ho

end Moment

end Curvature.Aggregation.TensorCoarea
