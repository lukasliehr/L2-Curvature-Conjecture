import Curvature.Aggregation.CapOperators
import Curvature.Aggregation.SignedPrefix.Pairs
import Curvature.Aggregation.SignedPrefix.Wave
import Curvature.Optical.PhaseSlab.CapOperator

/-!
# The cap fields and masses of a signed prefix

Definition `st:zp-s136:signed-prefix`, the spectral part. For a macrocap `Ω` the datum is an `L²`
class supported in the annulus `Λ/2 ≤ |ξ| ≤ 2Λ` and at `ξ/|ξ| ∈ Ω`, represented by a Borel function
which vanishes off this set. The cap field is `V_ν = ∫ e^{iλu}(af)η_νh dξ` and the mass is
`γ_ν = (∫ η_ν|h|²dξ)^{1/2}`. The amplitude is continuous in the point and the angle, hence bounded
in angle at every point. So the integral converges absolutely and does not depend on the
representative.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere σ)
open Initial.Annulus (Parameters)
open Initial.Differentiate (unit unit_measurable)
open Optical.PhaseSlab (joint_amplitude joint_b joint_continuousOn space)
open Spectral

namespace Spectral

/-- A jointly continuous function on the slab is an amplitude. -/
theorem Amplitude.of_continuousOn {J : Time.Domain} {a : ℝ × Space → Sphere → ℂ}
    (h : ContinuousOn (Function.uncurry a) (space J Space ×ˢ univ)) : Amplitude J a where
  borel := (h.comp_continuous (f := fun z : ↥(space J Space) × Sphere => (z.1.val,z.2))
    (by fun_prop) fun z => ⟨z.1.2,mem_univ _⟩).measurable
  bounded K hK hc := by
    obtain ⟨B,hB⟩ := (hc.prod isCompact_univ).exists_bound_of_continuousOn
      (h.mono (prod_mono hK (subset_univ _)))
    exact ⟨B,fun p hp θ => hB (p,θ) ⟨hp,mem_univ _⟩⟩

end Spectral

namespace CapSystem

variable {κ : CapConstants} {j : ℕ} (K : CapSystem κ j)

/-- The frequencies of the annulus `𝒜_Λ` with direction in `Ω`. -/
def cell (_ : CapSystem κ j) (Ω : Set Sphere) : Set Space :=
  {ξ | ξ ∈ annulus (2^j) ∧ unit ξ ∈ Ω}

theorem cell_subset (Ω : Set Sphere) : K.cell Ω ⊆ annulus (2^j) := fun _ h => h.1

theorem annulus_two : Support (annulus ((2:ℝ)^j)) := annulus_support (by positivity)

theorem cell_measurable (k : Fin κ.K₀) : MeasurableSet (K.cell (K.Ω k)) :=
  (annulus_two (j := j)).compact.measurableSet.inter (unit_measurable (K.Ω_borel k))

/-- A Borel representative of a class supported in the cell of `Ω`. It is a datum on the annulus
with the norm of the class. -/
theorem exists_cell_representative (k : Fin κ.K₀) (h₀ : classes (K.cell (K.Ω k))) :
    ∃ h, Represents (K.cell (K.Ω k)) h₀.val h ∧ Datum (annulus (2^j)) h ∧
      eLpNorm h 2 volume = ‖h₀.val‖ₑ := by
  obtain ⟨h,hh⟩ := exists_representative (K.cell_measurable k) h₀
  exact ⟨h,hh,hh.datum.mono (K.cell_subset _),hh.norm⟩

/-- `γ_ν = (∫ η_ν|h|²dξ)^{1/2}`. -/
theorem γ_eq {Q : Set Space} {h : Space → ℂ} {ν : Sphere} (hν : ν ∈ K.Γ) (d : Datum Q h) :
    K.γ h ν = √(∫ ξ, K.η ν (unit ξ) * ‖h ξ‖ ^ 2) := by
  rw [← (K.γ_sq hν d).2,Real.sqrt_sq (K.γ_nonneg h ν)]

end CapSystem

namespace SignedPrefix

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)

/-- The time interval of the prefix. -/
abbrev time : Time.Domain := Time.Domain.closedInterval X.datum.pos

/-- The amplitude `af` is continuous on the closed slab times the sphere. -/
theorem amplitude_continuousOn (r : ℕ) :
    ContinuousOn (Function.uncurry (X.amplitude r)) (space X.time Space ×ˢ univ) := by
  have h1 := joint_continuousOn (joint_amplitude X.phase)
  have h2 := joint_continuousOn (joint_b (P := X.phase))
  have h3 : Continuous fun z : (ℝ × Space) × Sphere => C.χ₀ z.1.2 :=
    C.smooth.continuous.comp (continuous_snd.comp continuous_fst)
  have h4 := (h2.sub (continuousOn_const (c := (1:ℝ)))).pow r
  refine ((h3.continuousOn.mul h1).mul h4).congr fun z _ => ?_
  change (X.b z.1 z.2)⁻¹ * (C.χ₀ z.1.2 * X.tau z.1 z.2 * (X.b z.1 z.2 - 1) ^ r) =
    C.χ₀ z.1.2 * ((X.b z.1 z.2)⁻¹ * X.tau z.1 z.2) * (X.b z.1 z.2 - 1) ^ r
  ring

/-- The complex amplitude `af`. -/
theorem amplitude_spec (r : ℕ) : Amplitude X.time fun x θ => (X.amplitude r x θ : ℂ) :=
  .of_continuousOn (Complex.continuous_ofReal.comp_continuousOn (X.amplitude_continuousOn r))

/-- The cap field `V_ν(t,x) = ∫ e^{iλu_ω(t,x)}(af)_ω(t,x)η_ν(ω)h(ξ) dξ` with `f = χ₀τβ^r`. -/
def V (j r : ℕ) (h : Space → ℂ) (ν : Sphere) (x : ℝ × Space) : ℂ :=
  (X.system j).op X.phase (fun x θ => (X.amplitude r x θ : ℂ)) ν h x

variable {j r : ℕ} {h g : Space → ℂ} {ν : Sphere} {x : ℝ × Space}

/-- The integral does not depend on the representative. -/
theorem V_congr (he : h =ᵐ[volume] g) : X.V j r h ν = X.V j r g ν :=
  (X.system j).op_congr X.phase _ ν he

section Datum

variable (d : Datum (annulus (2^j)) h)
include d

/-- The spectral integral over the annulus. -/
theorem V_apply : X.V j r h ν x = ∫ ξ in annulus (2^j),
    Complex.exp (Complex.I * ↑(‖ξ‖ * X.phase.u (x.1,x.2,unit ξ))) * X.amplitude r x (unit ξ) *
      ((X.system j).η ν (unit ξ) * h ξ) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => by
    rw [d.off ξ hξ,mul_zero,mul_zero]]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp only [hξ,integrand_origin,d.origin CapSystem.annulus_two,mul_zero]
  · simp only [integrand_apply _ _ _ hξ,angularMul,smul_eq_mul]
    ring

variable (hν : ν ∈ (X.system j).Γ)
include hν

/-- The integral converges absolutely at every point of the closed slab and equals the angular
integral of the ray transforms, and both depend only on the class of the datum. -/
theorem V_converges (hx : x.1 ∈ Icc 0 S) : Converges (fun θ => X.phase.u (x.1,x.2,θ))
    (fun θ => (X.amplitude r x θ : ℂ)) (angularMul ((X.system j).η ν) h) :=
  (field_spec X.phase (X.amplitude_spec r) ((X.system j).weighted_datum hν d)
    CapSystem.annulus_two).1 x ⟨hx,mem_univ _⟩

/-- The integral in polar coordinates, `dξ = λ²dλdω` with the round area. -/
theorem V_polar (hx : x.1 ∈ Icc 0 S) : X.V j r h ν x = ∫ ω : Sphere, ∫ l in Ioi (0:ℝ),
    l ^ 2 • (Complex.exp (Complex.I * ↑(l * X.phase.u (x.1,x.2,ω))) * X.amplitude r x ω *
      ((X.system j).η ν ω * h (l • (ω : Space)))) ∂volume ∂σ := by
  have h1 := (X.V_converges (r := r) d hν hx).frequency
  have h2 : StronglyMeasurable (integrand (fun θ => X.phase.u (x.1,x.2,θ))
      (fun θ => (X.amplitude r x θ : ℂ)) (angularMul ((X.system j).η ν) h)) := by
    have h3 : ContinuousOn (fun θ : Sphere => X.phase.u (x.1,x.2,θ)) univ :=
      (joint_continuousOn (Optical.PhaseSlab.joint_u (P := X.phase))).comp
        (by fun_prop : Continuous fun θ : Sphere => (x,θ)).continuousOn
          fun θ _ => ⟨⟨hx,mem_univ _⟩,mem_univ _⟩
    have h4 : ContinuousOn (fun θ : Sphere => (X.amplitude r x θ : ℂ)) univ :=
      Complex.continuous_ofReal.comp_continuousOn ((X.amplitude_continuousOn r).comp
        (by fun_prop : Continuous fun θ : Sphere => (x,θ)).continuousOn
          fun θ _ => ⟨⟨hx,mem_univ _⟩,mem_univ _⟩)
    exact integrand_measurable (continuousOn_univ.mp h3).measurable
      (continuousOn_univ.mp h4).stronglyMeasurable ((X.system j).weighted_datum hν d).borel
  refine (integral_rays h2 h1).trans (integral_congr_ae (.of_forall fun ω => ?_))
  refine setIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  simp only [integrand_ray _ _ _ ω hl,angularMul_ray _ _ ω hl,smul_eq_mul]
  ring_nf

/-- The cap field is a Borel function on the closed slab. -/
theorem V_borel : Measurable fun x : ↥(space X.time Space) => X.V j r h ν x :=
  (field_spec X.phase (X.amplitude_spec r) ((X.system j).weighted_datum hν d)
    CapSystem.annulus_two).2.1

end Datum

/-- The spectral integral with the scalar `c = □u` in place of the expansion. -/
theorem V_wave (hx : x.1 ∈ Icc 0 S) (h : Space → ℂ) : X.V j r h ν x =
    -(X.system j).op X.phase
      (fun x θ => ((C.χ₀ x.2 * X.wave x θ * (X.b x θ - 1) ^ r : ℝ) : ℂ)) ν h x := by
  rw [V,CapSystem.op,CapSystem.op,field,field,synthesis,synthesis,← integral_neg]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp only [hξ,integrand_origin,neg_zero]
  · simp only [integrand_apply _ _ _ hξ,X.amplitude_wave hx,Complex.ofReal_neg,smul_neg]

/-- For every macrocap, `L²` class supported there and exponent, a Borel representative exists, and
the masses and the cap fields are the same for all representatives. -/
theorem spectral_classes (k : Fin C.caps.K₀)
    (h₀ : classes ((X.system j).cell ((X.system j).Ω k))) :
    (∃ h, Represents ((X.system j).cell ((X.system j).Ω k)) h₀.val h) ∧
    ∀ h g, Represents ((X.system j).cell ((X.system j).Ω k)) h₀.val h →
      Represents ((X.system j).cell ((X.system j).Ω k)) h₀.val g →
      (∀ ν ∈ (X.system j).Γ, (X.system j).γ h ν = (X.system j).γ g ν) ∧
        ∀ (r : ℕ) (ν : Sphere), X.V j r h ν = X.V j r g ν := by
  refine ⟨exists_representative ((X.system j).cell_measurable k) h₀,fun h g hh hg => ?_⟩
  have he := hh.unique hg
  exact ⟨fun ν hν => (X.system j).γ_congr hν hh.datum hg.datum he,fun r ν => X.V_congr he⟩

end SignedPrefix

end Curvature.Aggregation
