import Curvature.Initial.RadialPlancherel.Line
import Curvature.Initial.ScalarAssembly.Rays

/-!
# Weighted spectral data and their radial integrals

Lemma 30.16, `st:coarea:radial-plancherel` (ii). The multiplier is
defined on the open half-line, with its zero extension used only
to evaluate the formulas on full ambient spaces. The entire factor
of radius squared appears in the radial function.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.RadialPlancherel
open Angular (Sphere Space σ)
open Coarea.Polar (radial weight polar_nonneg)

abbrev Multiplier := Positive → ℂ

def input (m : Multiplier) (h : Space → ℂ) (ξ : Space) :=
  extend m ‖ξ‖ * h ξ

def weighted (m : Multiplier) (h : Space → ℂ) (ξ : Space) :=
  ‖ξ‖ • input m h ξ

def φ (m : Multiplier) (h : Space → ℂ) (w : Sphere) (r : ℝ) :=
  r ^ 2 • input m h (r • w.val)

structure Data (m : Multiplier) (h : Space → ℂ) : Prop where
  multiplier : Measurable m
  borel : Measurable h
  first : Integrable (input m h) volume
  second : MemLp (weighted m h) 2 volume

variable {m : Multiplier} {h : Space → ℂ}

theorem input_measurable (hm : Measurable m) (hh : Measurable h) :
    Measurable (input m h) :=
  ((extension hm).1.comp measurable_norm).mul hh

theorem weighted_measurable (hm : Measurable m) (hh : Measurable h) :
    Measurable (weighted m h) :=
  measurable_norm.smul (input_measurable hm hh)

theorem origin (hm : Measurable m) (h : Space → ℂ) :
    input m h 0 = 0 ∧ weighted m h 0 = 0 := by
  simp [input,weighted,(extension hm).2.2 0 (by simp [Positive])]

theorem φ_value (hm : Measurable m) (h : Space → ℂ) (w : Sphere) (r : Positive) :
    φ m h w r = m r * h (r.val • w.val) * (r.val:ℂ)^2 := by
  have hr : 0 < r.val := r.property
  rw [φ,input,norm_smul,Real.norm_of_nonneg hr.le,norm_eq_of_mem_sphere,mul_one,
    (extension hm).2.1,Complex.real_smul,Complex.ofReal_pow,mul_comm]

theorem first_size (m : Multiplier) (h : Space → ℂ) (ξ : Space) :
    ‖input m h ξ‖ₑ = ‖extend m ‖ξ‖‖ₑ * ‖h ξ‖ₑ := enorm_mul _ _

theorem second_size (m : Multiplier) (h : Space → ℂ) (ξ : Space) :
    ‖weighted m h ξ‖ₑ ^ 2 = ‖extend m ‖ξ‖‖ₑ ^ 2 * ‖ξ‖ₑ ^ 2 * ‖h ξ‖ₑ ^ 2 := by
  rw [weighted,enorm_smul,enorm_norm,first_size,mul_pow,mul_pow]
  ac_rfl

theorem data_iff (hm : Measurable m) (hh : Measurable h) :
    Data m h ↔
      (∫⁻ ξ, ‖extend m ‖ξ‖‖ₑ * ‖h ξ‖ₑ) < ⊤ ∧
      (∫⁻ ξ, ‖extend m ‖ξ‖‖ₑ ^ 2 * ‖ξ‖ₑ ^ 2 * ‖h ξ‖ₑ ^ 2) < ⊤ := by
  simp_rw [← first_size,← second_size,← mem_two (weighted_measurable hm hh)]
  exact ⟨fun d => ⟨hasFiniteIntegral_iff_enorm.mp d.first.2,d.second⟩,
    fun h => ⟨hm,hh,⟨(input_measurable hm hh).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr h.1⟩,h.2⟩⟩

def mass (m : Multiplier) (h : Space → ℂ) (w : Sphere) :=
  ∫⁻ r, ‖φ m h w r‖ₑ ∂radial

def energy (m : Multiplier) (h : Space → ℂ) (w : Sphere) :=
  ∫⁻ r, ‖φ m h w r‖ₑ^2 ∂radial

def Z (m : Multiplier) (h : Space → ℂ) :=
  {w | mass m h w = ⊤ ∨ energy m h w = ⊤}

theorem mass_eq (m : Multiplier) (h : Space → ℂ) :
    mass m h = ScalarAssembly.rayMass (input m h) := by
  funext w
  simp only [mass,ScalarAssembly.rayMass,φ,enorm_smul,Real.enorm_of_nonneg (sq_nonneg _),weight]

theorem energy_eq (m : Multiplier) (h : Space → ℂ) (w : Sphere) :
    energy m h w =
      ∫⁻ r, weight (fun ξ => ‖weighted m h ξ‖ₑ ^ 2) (r,w) ∂radial := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  have hp : 0 < r := hr
  simp only [weight,weighted,φ,enorm_smul,norm_smul,norm_eq_of_mem_sphere,
    Real.norm_of_nonneg hp.le,mul_one,Real.enorm_of_nonneg hp.le,
    Real.enorm_of_nonneg (sq_nonneg r),ENNReal.ofReal_pow hp.le]
  ring

namespace Data
variable (d : Data m h)
include d

theorem φ_measurable : Measurable (fun z : Sphere × ℝ => φ m h z.1 z.2) :=
  (measurable_snd.pow_const 2).smul ((input_measurable d.multiplier d.borel).comp
    (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))

theorem mass_measurable : Measurable (mass m h) := d.φ_measurable.enorm.lintegral_prod_right'

theorem energy_measurable : Measurable (energy m h) :=
  (d.φ_measurable.enorm.pow_const (2:ℕ)).lintegral_prod_right'

theorem mass_total : (∫⁻ w, mass m h w ∂σ) = ∫⁻ ξ, ‖input m h ξ‖ₑ := by
  rw [mass_eq,ScalarAssembly.rayMass_integral (input_measurable d.multiplier d.borel),
    eLpNorm_one_eq_lintegral_enorm]

theorem energy_total : (∫⁻ w, energy m h w ∂σ) = ∫⁻ ξ, ‖weighted m h ξ‖ₑ^2 := by
  rw [(polar_nonneg ((weighted_measurable d.multiplier d.borel).enorm.pow_const (2:ℕ))).2.1]
  exact lintegral_congr (energy_eq m h)

theorem good : ∀ᵐ w ∂σ, w ∉ Z m h := by
  have h₁ : ∀ᵐ w ∂σ, mass m h w < ⊤ :=
    ae_lt_top d.mass_measurable (by rw [d.mass_total]; exact (hasFiniteIntegral_iff_enorm.mp d.first.2).ne)
  have h₂ : ∀ᵐ w ∂σ, energy m h w < ⊤ :=
    ae_lt_top d.energy_measurable (by
      rw [d.energy_total]
      exact ((mem_two (weighted_measurable d.multiplier d.borel)).mp d.second).ne)
  filter_upwards [h₁,h₂] with w h₁ h₂
  exact not_or.mpr ⟨h₁.ne,h₂.ne⟩

theorem exceptional : MeasurableSet (Z m h) ∧ σ (Z m h) = 0 := by
  refine ⟨(measurableSet_eq_fun d.mass_measurable measurable_const).union
    (measurableSet_eq_fun d.energy_measurable measurable_const),?_⟩
  simpa only [not_not,setOf_mem_eq] using ae_iff.mp d.good

end Data
end Curvature.Initial.RadialPlancherel
