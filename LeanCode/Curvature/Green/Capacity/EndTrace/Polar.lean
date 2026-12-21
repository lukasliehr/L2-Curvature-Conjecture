import Curvature.Measure.PolarIntegral
import Curvature.Harmonic.Chart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Radial integration over a closed range of radii

For `st:green:end-trace` and `st:green:core-capacity`, use the
original Euclidean volume in the annulus and the Euclidean surface
area on the unit sphere. Both endpoint spheres are null.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff Real
noncomputable section

namespace Curvature.Green.Capacity

open Harmonic (X)
open Angular (Sphere σ)

def annulus (a b : ℝ) : Set X := {x | a < ‖x‖ ∧ ‖x‖ < b}
def shell (a b : ℝ) : Set X := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}

variable {a b : ℝ} {f : X → ℝ}

theorem annulus_open : IsOpen (annulus a b) := isOpen_Ioo.preimage continuous_norm

theorem shell_compact : IsCompact (shell a b) :=
  (isCompact_closedBall (0:X) b).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)

theorem annulus_sub : annulus a b ⊆ shell a b := fun _ h => ⟨h.1.le,h.2.le⟩

namespace EndTrace

theorem radial_norm (θ : Sphere) {t : ℝ} (ht : 0 ≤ t) : ‖t • (θ : X)‖ = t := by
  rw [norm_smul,Real.norm_of_nonneg ht,norm_eq_of_mem_sphere θ,mul_one]

theorem in_shell (ha : 0 < a) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc a b) :
    t • (θ : X) ∈ shell a b := by
  change ‖t • (θ : X)‖ ∈ Icc a b
  rwa [radial_norm θ (ha.le.trans ht.1)]

def angularIntegral (a b : ℝ) (f : X → ℝ) (θ : Sphere) :=
  ∫ t in Icc a b, t^2 * f (t • (θ : X))

theorem polar (ha : 0 < a) (hf : ContinuousOn f (shell a b)) :
    Integrable (angularIntegral a b f) σ ∧
    (∫ x in annulus a b, f x) = ∫ θ, angularIntegral a b f θ ∂σ := by
  letI : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F (z : ℝ × Sphere) := z.1 ^ 2 * f (z.1 • (z.2 : X))
  have hc : ContinuousOn F (Icc a b ×ˢ univ) :=
    (continuousOn_fst.pow 2).mul (hf.comp
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun z hz => in_shell ha z.2 hz.1))
  have hi : Integrable F ((volume.restrict (Icc a b)).prod σ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  refine ⟨hi.integral_prod_right,?_⟩
  let A := annulus a b
  have hm : Integrable (A.indicator f) volume :=
    (integrable_indicator_iff annulus_open.measurableSet).mpr
      ((hf.integrableOn_compact shell_compact).mono_set annulus_sub)
  have he : (fun r : ℝ => r ^ 2 • ∫ θ : Sphere, A.indicator f (r • (θ : X)) ∂σ)
      =ᵐ[volume.restrict (Ioi (0:ℝ))] (Ioo a b).indicator (fun r => ∫ θ, F (r,θ) ∂σ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hh (θ : Sphere) : r • (θ : X) ∈ A ↔ r ∈ Ioo a b := by
      change ‖r • (θ : X)‖ ∈ Ioo a b ↔ _
      rw [radial_norm θ (le_of_lt hr)]
    by_cases h : r ∈ Ioo a b
    · simp only [indicator_of_mem ((hh _).mpr h),indicator_of_mem h,F,smul_eq_mul,integral_const_mul]
    · simp only [indicator_of_notMem (mt (hh _).mp h),indicator_of_notMem h,integral_zero,smul_zero]
  rw [← integral_indicator annulus_open.measurableSet,integral_polar_three hm,
    integral_congr_ae he,integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (show Ioo a b ⊆ Ioi 0 from fun _ h => ha.trans h.1),
    Measure.restrict_congr_set Ioo_ae_eq_Icc,← integral_prod _ hi,integral_prod_symm _ hi]
  rfl

theorem annulus_volume (ha : 0 < a) (hb : a < b) :
    volume.real (annulus a b) = 4*π * ((b^3 - a^3)/3) := by
  have he := (polar (b := b) ha (continuousOn_const (c := (1:ℝ)))).2
  have hh (θ : Sphere) : angularIntegral a b (fun _ => 1) θ = (b^3 - a^3)/3 := by
    simp only [angularIntegral,mul_one,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hb.le,integral_pow]
    norm_num
  simp_rw [hh] at he
  rwa [setIntegral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,Angular.sphere_mass] at he

end EndTrace
end Curvature.Green.Capacity
