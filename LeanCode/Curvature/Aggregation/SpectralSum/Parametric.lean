import Curvature.Aggregation.AssembledError.Operator
import Curvature.Strichartz.Parametrix.Derivatives

/-!
# Continuity and differentiation of the frequency integral

For Definition `st:fd147-1:operators`. The integral `∫ e^{iλφ(x,ω)} a(x,ω) g(ξ) dξ` is continuous in
the parameter if the phase and the amplitude are jointly continuous and `g ∈ L¹`. If they have
jointly continuous derivatives in x and `λg ∈ L¹`, then the derivative passes under the integral,

  `∂_v(A_a g) = A_{∂_v a} g + i A_{(∂_vφ)a}(λg)`.

The parameter runs through a real normed space, for example a slice at a fixed time. The fibre is
any complex normed space.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.SpectralSum

open Angular (Space Sphere)
open AssembledError (synthesis_combine synthesis_integrable)
open Initial.Differentiate (unit)
open Optical.Lapse.FixedExterior (JointOn)
open Spectral (integrand integrand_apply integrand_norm integrand_origin synthesis)
open Strichartz (radialPower)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

section Continuity

variable {X : Type*} [TopologicalSpace X] {K : Set X} {x₀ : X}

/-- A jointly continuous function is bounded near a point, uniformly in the angle. -/
theorem bounded_near {Y : Type*} [NormedAddCommGroup Y] {a : X → Sphere → Y}
    (ha : ContinuousOn (fun z : X × Sphere => a z.1 z.2) (K ×ˢ univ)) (hx : x₀ ∈ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝[K] x₀, ∀ θ, ‖a x θ‖ ≤ C := by
  have h0 : ContinuousOn (fun θ => a x₀ θ) (univ : Set Sphere) :=
    ha.comp (Continuous.prodMk_right x₀).continuousOn fun θ _ => ⟨hx,mem_univ θ⟩
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h0
  refine ⟨max C 0 + 1,by positivity,?_⟩
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ θ ∈ (univ : Set Sphere), x ∈ K → ‖a x θ‖ ≤ max C 0 + 1 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun x θ => x ∈ K → ‖a x θ‖ ≤ max C 0 + 1) fun θ _ => ?_
    have h2 : ‖a x₀ θ‖ < max C 0 + 1 :=
      (hC θ (mem_univ _)).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _))
    have h3 := (ha (x₀,θ) ⟨hx,mem_univ _⟩).norm.eventually_lt_const h2
    rw [eventually_nhdsWithin_iff] at h3
    filter_upwards [h3] with z hz hk
    exact (hz ⟨hk,mem_univ _⟩).le
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h1] with x hx' hk θ
  exact hx' θ (mem_univ _) hk

theorem fibre_continuous {Y : Type*} [TopologicalSpace Y] {a : X → Sphere → Y}
    (ha : ContinuousOn (fun z : X × Sphere => a z.1 z.2) (K ×ˢ univ)) (hx : x₀ ∈ K) :
    Continuous (a x₀) :=
  ha.comp_continuous (Continuous.prodMk_right x₀) fun θ => ⟨hx,mem_univ θ⟩

theorem at_point {Y : Type*} [TopologicalSpace Y] {b : X → Sphere → Y}
    (hb : Continuous fun z : X × Sphere => b z.1 z.2) (x : X) : Continuous (b x) :=
  hb.comp (Continuous.prodMk_right x)

/-- The frequency integral is continuous in a parameter. -/
theorem synthesis_continuousOn [FirstCountableTopology X] {φ : X → Sphere → ℝ}
    {a : X → Sphere → V} {g : Space → ℂ}
    (hφ : ContinuousOn (fun z : X × Sphere => φ z.1 z.2) (K ×ˢ univ))
    (ha : ContinuousOn (fun z : X × Sphere => a z.1 z.2) (K ×ˢ univ))
    (hg : Integrable g volume) : ContinuousOn (fun x => synthesis (φ x) (a x) g) K := by
  intro x₀ hx₀
  obtain ⟨C,-,hb⟩ := bounded_near ha hx₀
  refine continuousWithinAt_of_dominated (bound := fun ξ => C * ‖g ξ‖) ?_ ?_
    (hg.norm.const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (synthesis_integrable (fibre_continuous hφ hx) (fibre_continuous ha hx)
      hg).aestronglyMeasurable
  · filter_upwards [hb] with x hx
    exact .of_forall fun ξ => (integrand_norm _ _ _ ξ).trans
      (mul_le_mul_of_nonneg_right (hx _) (norm_nonneg _))
  · refine .of_forall fun ξ => ?_
    by_cases hξ : ξ = 0
    · simp only [hξ,integrand_origin]
      exact continuousWithinAt_const
    · simp only [integrand_apply _ _ _ hξ]
      have h0 : MapsTo (fun x : X => (x,unit ξ)) K (K ×ˢ univ) := fun x hx => ⟨hx,mem_univ _⟩
      have h1 : ContinuousWithinAt (fun x => φ x (unit ξ)) K x₀ :=
        (hφ (x₀,unit ξ) ⟨hx₀,mem_univ _⟩).comp (f := fun x : X => (x,unit ξ))
          (Continuous.prodMk_left _).continuousWithinAt h0
      have h2 : ContinuousWithinAt (fun x => a x (unit ξ)) K x₀ :=
        (ha (x₀,unit ξ) ⟨hx₀,mem_univ _⟩).comp (f := fun x : X => (x,unit ξ))
          (Continuous.prodMk_left _).continuousWithinAt h0
      have h3 : Continuous fun s : ℝ => Complex.exp (Complex.I * ↑(‖ξ‖ * s)) * g ξ := by fun_prop
      exact (h3.continuousAt.comp_continuousWithinAt h1).smul h2

end Continuity

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → Sphere → ℝ}
    {a : E → Sphere → V} {φ' : E → Sphere → E →L[ℝ] ℝ} {a' : E → Sphere → E →L[ℝ] V}
    {g : Space → ℂ}

/-- The differential of one frequency. -/
def integrandD (φ : E → Sphere → ℝ) (a : E → Sphere → V) (φ' : E → Sphere → E →L[ℝ] ℝ)
    (a' : E → Sphere → E →L[ℝ] V) (g : Space → ℂ) (y : E) (ξ : Space) : E →L[ℝ] V :=
  integrand (φ y) (a' y) g ξ +
    Complex.I • integrand (φ y) (fun θ => (φ' y θ).smulRight (a y θ)) (radialPower 1 g) ξ

theorem integrandD_apply (y v : E) (ξ : Space) : integrandD φ a φ' a' g y ξ v =
    integrand (φ y) (fun θ => a' y θ v) g ξ + Complex.I •
      integrand (φ y) (fun θ => ((φ' y θ v : ℝ) : ℂ) • a y θ) (radialPower 1 g) ξ := by
  by_cases hξ : ξ = 0
  · simp only [integrandD,hξ,integrand_origin,smul_zero,add_zero,zero_apply]
  · simp only [integrandD,integrand_apply _ _ _ hξ]
    change (Complex.exp (Complex.I * ↑(‖ξ‖ * φ y (unit ξ))) * g ξ) • a' y (unit ξ) v +
      Complex.I • ((Complex.exp (Complex.I * ↑(‖ξ‖ * φ y (unit ξ))) * radialPower 1 g ξ) •
        (φ' y (unit ξ) v • a y (unit ξ))) = _
    rw [Complex.coe_smul]

theorem integrand_hasFDerivAt (y : E) (ξ : Space)
    (dφ : ∀ θ, HasFDerivAt (fun y => φ y θ) (φ' y θ) y)
    (da : ∀ θ, HasFDerivAt (fun y => a y θ) (a' y θ) y) :
    HasFDerivAt (fun y => integrand (φ y) (a y) g ξ) (integrandD φ a φ' a' g y ξ) y := by
  by_cases hξ : ξ = 0
  · subst hξ
    have h : integrandD φ a φ' a' g y 0 = 0 := by
      simp only [integrandD,integrand_origin,smul_zero,add_zero]
    rw [h]
    simp only [integrand_origin]
    exact hasFDerivAt_const _ _
  · have h1 := (AssembledError.phaseExp_deriv ‖ξ‖ (g ξ) (φ y (unit ξ))).hasFDerivAt.comp y
      (dφ (unit ξ))
    have h2 := h1.smul (da (unit ξ))
    simp only [integrand_apply _ _ _ hξ]
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [integrandD_apply,integrand_apply _ _ _ hξ,integrand_apply _ _ _ hξ]
    change AssembledError.phaseExp ‖ξ‖ (g ξ) (φ y (unit ξ)) • a' y (unit ξ) v +
      (φ' y (unit ξ) v • (Complex.I * ‖ξ‖ * AssembledError.phaseExp ‖ξ‖ (g ξ) (φ y (unit ξ)))) •
        a y (unit ξ) = _
    rw [AssembledError.phaseExp,radialPower,Complex.real_smul,smul_smul,smul_smul,pow_one]
    congr 2
    ring

variable (hφ : Continuous fun z : E × Sphere => φ z.1 z.2)
    (ha : Continuous fun z : E × Sphere => a z.1 z.2)
    (hφ' : Continuous fun z : E × Sphere => φ' z.1 z.2)
    (ha' : Continuous fun z : E × Sphere => a' z.1 z.2)
    (h0 : Integrable g volume) (h1 : Integrable (radialPower 1 g) volume)
include hφ ha hφ' ha' h0 h1

omit hφ ha' h0 h1 in
theorem smulRight_continuous :
    Continuous fun z : E × Sphere => (φ' z.1 z.2).smulRight (a z.1 z.2) :=
  ((ContinuousLinearMap.smulRightL ℝ E V).continuous.comp hφ').clm_apply ha

/-- The derivative passes under the frequency integral. -/
theorem synthesis_hasFDerivAt (dφ : ∀ y θ, HasFDerivAt (fun y => φ y θ) (φ' y θ) y)
    (da : ∀ y θ, HasFDerivAt (fun y => a y θ) (a' y θ) y) (x : E) :
    ∃ L : E →L[ℝ] V, HasFDerivAt (fun y => synthesis (φ y) (a y) g) L x ∧
      ∀ v, L v = synthesis (φ x) (fun θ => a' x θ v) g + Complex.I •
        synthesis (φ x) (fun θ => ((φ' x θ v : ℝ) : ℂ) • a x θ) (radialPower 1 g) := by
  have hr := smulRight_continuous ha hφ'
  have hr' (y : E) : Continuous fun θ => (φ' y θ).smulRight (a y θ) :=
    at_point (b := fun y θ => (φ' y θ).smulRight (a y θ)) hr y
  have hi (y : E) : Integrable (integrandD φ a φ' a' g y) volume := by
    have i1 := synthesis_integrable (V := E →L[ℝ] V) (at_point hφ y) (at_point ha' y) h0
    have i2 := (synthesis_integrable (V := E →L[ℝ] V) (at_point hφ y) (hr' y) h1).smul Complex.I
    exact (i1.add i2).congr (.of_forall fun _ => rfl)
  obtain ⟨C,-,hC⟩ := bounded_near (K := univ) (x₀ := x) ha'.continuousOn (mem_univ x)
  obtain ⟨C',-,hC'⟩ := bounded_near (K := univ) (x₀ := x)
    (a := fun y θ => (φ' y θ).smulRight (a y θ)) hr.continuousOn (mem_univ x)
  rw [nhdsWithin_univ] at hC hC'
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure Space))
    (F := fun y ξ => integrand (φ y) (a y) g ξ) (F' := integrandD φ a φ' a' g) (x₀ := x)
    (bound := fun ξ => C * ‖g ξ‖ + C' * ‖radialPower 1 g ξ‖) (hC.and hC')
    (.of_forall fun y =>
      (synthesis_integrable (at_point hφ y) (at_point ha y) h0).aestronglyMeasurable)
    (synthesis_integrable (at_point hφ x) (at_point ha x) h0) (hi x).aestronglyMeasurable
    (.of_forall fun ξ y hy => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (integrand_norm _ _ _ ξ).trans
          (mul_le_mul_of_nonneg_right (hy.1 _) (norm_nonneg _))
      · rw [norm_smul,Complex.norm_I,one_mul]
        exact (integrand_norm _ _ _ ξ).trans
          (mul_le_mul_of_nonneg_right (hy.2 _) (norm_nonneg _)))
    ((h0.norm.const_mul C).add (h1.norm.const_mul C'))
    (.of_forall fun ξ y _ => integrand_hasFDerivAt y ξ (dφ y) (da y))
  refine ⟨_,hd,fun v => ?_⟩
  rw [ContinuousLinearMap.integral_apply (hi x)]
  simp only [integrandD_apply]
  have h2 : Continuous fun θ => a' x θ v := (at_point ha' x).clm_apply continuous_const
  have h3 : Continuous fun θ => ((φ' x θ v : ℝ) : ℂ) • a x θ :=
    (Complex.continuous_ofReal.comp ((at_point hφ' x).clm_apply continuous_const)).smul
      (at_point ha x)
  exact synthesis_combine (synthesis_integrable (at_point hφ x) h2 h0)
    (synthesis_integrable (at_point hφ x) h3 h1) Complex.I

end Derivative

end Curvature.Aggregation.SpectralSum
