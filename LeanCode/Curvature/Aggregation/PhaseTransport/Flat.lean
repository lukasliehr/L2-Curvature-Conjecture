import Curvature.Aggregation.SpectralPoint
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tensor syntheses that depend on a parameter

Analytic part of Lemma `st:aggregation:phase`. A synthesis whose phase and amplitude depend on a
parameter is continuous, and differentiable under the integral. The phase contributes a second
synthesis with the datum multiplied by the radius. The datum is supported in a compact set, so
that all integrands are dominated by a multiple of its absolute value.
-/

open Filter MeasureTheory Metric Set
open scoped Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.Spectral

open Angular (Space Sphere)
open Initial.Differentiate (unit unit_measurable)

variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
    [NormedSpace ℂ V] {Q : Set Space} {h : Space → ℂ} {C : ℝ}

/-- The datum multiplied by the radius. -/
def radiusMul (h : Space → ℂ) (ξ : Space) : ℂ := (‖ξ‖ : ℂ) * h ξ

theorem Datum.radiusMul (d : Datum Q h) (hQ : Support Q) : Datum Q (radiusMul h) := by
  obtain ⟨R,hR⟩ := hQ.compact.isBounded.exists_norm_le
  refine (d.mul (m := fun ξ => (‖ξ‖ : ℂ)) (C := R) ?_ fun ξ hξ => ?_).1
  · exact Complex.measurable_ofReal.comp measurable_norm
  · rw [Complex.norm_real,norm_norm]
    exact hR ξ hξ

section Continuity

variable {φ : Z → Sphere → ℝ} {a : Z → Sphere → V} {s : Set Z} {z₀ : Z}

omit [NormedSpace ℝ Z] in
/-- Dominated convergence for a synthesis with a parameter. -/
theorem synthesis_continuousWithinAt (d : Datum Q h) (hQ : Support Q)
    (hφ : ∀ᶠ z in 𝓝[s] z₀, Measurable (φ z)) (ha : ∀ᶠ z in 𝓝[s] z₀, StronglyMeasurable (a z))
    (hb : ∀ᶠ z in 𝓝[s] z₀, ∀ θ, ‖a z θ‖ ≤ C)
    (hcφ : ∀ θ, ContinuousWithinAt (fun z => φ z θ) s z₀)
    (hca : ∀ θ, ContinuousWithinAt (fun z => a z θ) s z₀) :
    ContinuousWithinAt (fun z => synthesis (φ z) (a z) h) s z₀ := by
  refine continuousWithinAt_of_dominated (bound := fun ξ => C * ‖h ξ‖) ?_ ?_
    ((d.integrable hQ).norm.const_mul C) (Eventually.of_forall fun ξ => ?_)
  · filter_upwards [hφ,ha] with z h1 h2
    exact (integrand_measurable h1 h2 d.borel).aestronglyMeasurable
  · filter_upwards [hb] with z h1
    exact Eventually.of_forall fun ξ => (integrand_norm _ _ _ ξ).trans
      (mul_le_mul_of_nonneg_right (h1 _) (norm_nonneg _))
  · by_cases hξ : ξ = 0
    · subst hξ
      simp only [integrand_origin]
      exact continuousWithinAt_const
    · simp only [integrand_apply _ _ _ hξ]
      have h1 : ContinuousWithinAt (fun z => ‖ξ‖ * φ z (unit ξ)) s z₀ :=
        continuousWithinAt_const.mul (hcφ _)
      have h2 : ContinuousWithinAt (fun z => Complex.exp (Complex.I * ↑(‖ξ‖ * φ z (unit ξ))))
          s z₀ := (Complex.continuous_exp.comp (continuous_const.mul
            Complex.continuous_ofReal)).continuousAt.comp_continuousWithinAt h1
      exact (h2.mul continuousWithinAt_const).smul (hca _)

end Continuity

section Derivative

variable {φ : Z → Sphere → ℝ} {a : Z → Sphere → V} {φ' : Z → Sphere → Z →L[ℝ] ℝ}
    {a' : Z → Sphere → Z →L[ℝ] V} {z z₀ : Z}

/-- The derivative of an integrand in the parameter. -/
def integrandD (φ : Sphere → ℝ) (a : Sphere → V) (φ' : Sphere → Z →L[ℝ] ℝ)
    (a' : Sphere → Z →L[ℝ] V) (h : Space → ℂ) (ξ : Space) : Z →L[ℝ] V :=
  open Classical in
  if ξ = 0 then 0 else
    (Complex.exp (Complex.I * ↑(‖ξ‖ * φ (unit ξ))) * h ξ) • a' (unit ξ) +
      (φ' (unit ξ)).smulRight ((Complex.exp (Complex.I * ↑(‖ξ‖ * φ (unit ξ))) *
        (‖ξ‖ * h ξ) * Complex.I) • a (unit ξ))

theorem integrandD_apply {φ : Sphere → ℝ} {a : Sphere → V} {φ' : Sphere → Z →L[ℝ] ℝ}
    {a' : Sphere → Z →L[ℝ] V} (h : Space → ℂ) (ξ : Space) (x : Z) :
    integrandD φ a φ' a' h ξ x = integrand φ (fun θ => a' θ x) h ξ +
      integrand φ (fun θ => (Complex.I * (φ' θ x : ℂ)) • a θ) (radiusMul h) ξ := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [integrand_origin,integrand_origin,integrandD,if_pos rfl]
    exact (add_zero _).symm
  · rw [integrand_apply _ _ _ hξ,integrand_apply _ _ _ hξ,integrandD,if_neg hξ]
    change (_ : ℂ) • a' (unit ξ) x + φ' (unit ξ) x • (_ : ℂ) • a (unit ξ) = _
    rw [smul_smul,← Complex.coe_smul,smul_smul,radiusMul]
    congr 2
    ring

theorem integrandD_norm {φ : Sphere → ℝ} {a : Sphere → V} {φ' : Sphere → Z →L[ℝ] ℝ}
    {a' : Sphere → Z →L[ℝ] V} (h : Space → ℂ) {ξ : Space} {R : ℝ} (hC : 0 ≤ C)
    (hR : ‖ξ‖ ≤ R) (h1 : ‖a (unit ξ)‖ ≤ C) (h2 : ‖φ' (unit ξ)‖ ≤ C) (h3 : ‖a' (unit ξ)‖ ≤ C) :
    ‖integrandD φ a φ' a' h ξ‖ ≤ (C + R * C ^ 2) * ‖h ξ‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [integrandD_apply]
  have h4 : ‖integrand φ (fun θ => a' θ x) h ξ‖ ≤ (C * ‖x‖) * ‖h ξ‖ :=
    (integrand_norm _ _ _ ξ).trans (mul_le_mul_of_nonneg_right
      ((a' (unit ξ)).le_of_opNorm_le h3 x) (norm_nonneg _))
  have h5 : ‖integrand φ (fun θ => (Complex.I * (φ' θ x : ℂ)) • a θ) (radiusMul h) ξ‖ ≤
      (C * ‖x‖ * C) * (R * ‖h ξ‖) := by
    refine (integrand_norm _ _ _ ξ).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
      exact mul_le_mul ((φ' (unit ξ)).le_of_opNorm_le h2 x) h1 (norm_nonneg _) (by positivity)
    · rw [radiusMul,norm_mul,Complex.norm_real,norm_norm]
      exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h4 h5
    _ = _ := by ring

theorem integrandD_measurable {φ : Sphere → ℝ} {a : Sphere → V} {φ' : Sphere → Z →L[ℝ] ℝ}
    {a' : Sphere → Z →L[ℝ] V} (hφ : Measurable φ) (ha : StronglyMeasurable a)
    (hφ' : StronglyMeasurable φ') (ha' : StronglyMeasurable a') (hh : Measurable h) :
    StronglyMeasurable (integrandD φ a φ' a' h) := by
  classical
  have h0 : MeasurableSet {ξ : Space | ξ = 0} := measurableSet_singleton 0
  have h1 : Measurable fun ξ : Space => Complex.exp (Complex.I * ↑(‖ξ‖ * φ (unit ξ))) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_norm.mul (hφ.comp unit_measurable))))
  have h2 : Measurable fun ξ : Space => (‖ξ‖ : ℂ) := Complex.measurable_ofReal.comp measurable_norm
  refine StronglyMeasurable.ite h0 stronglyMeasurable_const (.add ?_ ?_)
  · exact (h1.mul hh).stronglyMeasurable.smul (ha'.comp_measurable unit_measurable)
  · refine isBoundedBilinearMap_smulRight.continuous.comp_stronglyMeasurable
      ((hφ'.comp_measurable unit_measurable).prodMk
        (.smul ?_ (ha.comp_measurable unit_measurable)))
    exact ((h1.mul (h2.mul hh)).mul measurable_const).stronglyMeasurable

theorem integrand_hasFDerivAt (h : Space → ℂ) (ξ : Space)
    (hφ : ∀ θ, HasFDerivAt (fun z => φ z θ) (φ' z θ) z)
    (ha : ∀ θ, HasFDerivAt (fun z => a z θ) (a' z θ) z) :
    HasFDerivAt (fun z => integrand (φ z) (a z) h ξ)
      (integrandD (φ z) (a z) (φ' z) (a' z) h ξ) z := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [integrand_origin]
    rw [integrandD,if_pos rfl]
    exact hasFDerivAt_const _ _
  · simp only [integrand_apply _ _ _ hξ]
    rw [integrandD,if_neg hξ]
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ↑(‖ξ‖ * t)) * h ξ)
        (Complex.exp (Complex.I * ↑(‖ξ‖ * φ z (unit ξ))) * (Complex.I * ‖ξ‖) * h ξ)
        (φ z (unit ξ)) := by
      have h2 : HasDerivAt (fun t : ℝ => ((‖ξ‖ * t : ℝ) : ℂ)) (‖ξ‖ : ℂ) (φ z (unit ξ)) := by
        have h3 := ((hasDerivAt_id (φ z (unit ξ))).const_mul ‖ξ‖).ofReal_comp
        rwa [mul_one] at h3
      exact ((h2.const_mul Complex.I).cexp).mul_const _
    have h4 := (h1.hasFDerivAt.comp z (hφ (unit ξ))).smul (ha (unit ξ))
    refine h4.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    change (_ : ℂ) • a' z (unit ξ) x + (φ' z (unit ξ) x • (_ : ℂ)) • a z (unit ξ) =
      (_ : ℂ) • a' z (unit ξ) x + φ' z (unit ξ) x • (_ : ℂ) • a z (unit ξ)
    rw [smul_assoc]
    congr 3
    ring

/-- Differentiation of a synthesis under the integral. -/
theorem synthesis_hasFDerivAt (d : Datum Q h) (hQ : Support Q)
    (hφ : ∀ᶠ z in 𝓝 z₀, Measurable (φ z)) (ha : ∀ᶠ z in 𝓝 z₀, StronglyMeasurable (a z))
    (hφ' : StronglyMeasurable (φ' z₀)) (ha' : StronglyMeasurable (a' z₀))
    (hb : ∀ᶠ z in 𝓝 z₀, ∀ θ, ‖a z θ‖ ≤ C ∧ ‖φ' z θ‖ ≤ C ∧ ‖a' z θ‖ ≤ C)
    (hd : ∀ᶠ z in 𝓝 z₀, ∀ θ, HasFDerivAt (fun z => φ z θ) (φ' z θ) z ∧
      HasFDerivAt (fun z => a z θ) (a' z θ) z) :
    ∃ L : Z →L[ℝ] V, HasFDerivAt (fun z => synthesis (φ z) (a z) h) L z₀ ∧
      ∀ x, L x = synthesis (φ z₀) (fun θ => a' z₀ θ x) h +
        synthesis (φ z₀) (fun θ => (Complex.I * (φ' z₀ θ x : ℂ)) • a z₀ θ) (radiusMul h) := by
  obtain ⟨R,hR⟩ := hQ.compact.isBounded.exists_norm_le
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb.self_of_nhds (unit 0)).1
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff_ball.mp (hb.and hd)
  have hbound : ∀ z ∈ ball z₀ ε, ∀ ξ, ‖integrandD (φ z) (a z) (φ' z) (a' z) h ξ‖ ≤
      (C + R * C ^ 2) * ‖h ξ‖ := by
    intro z hz ξ
    obtain ⟨h1,h2,h3⟩ := (hball z hz).1 (unit ξ)
    by_cases hξ : ξ ∈ Q
    · exact integrandD_norm h hC (hR ξ hξ) h1 h2 h3
    · have h4 := integrandD_norm (φ := φ z) h hC le_rfl h1 h2 h3
      rw [d.off ξ hξ,norm_zero,mul_zero] at h4 ⊢
      exact h4
  have h0 := hφ.self_of_nhds
  have h1 := ha.self_of_nhds
  have h2 := (hball z₀ (mem_ball_self hε)).1
  have h3 := integrandD_measurable h0 h1 hφ' ha' d.borel
  have h4 : Integrable (fun ξ => (C + R * C ^ 2) * ‖h ξ‖) volume :=
    (d.integrable hQ).norm.const_mul _
  have h5 : Integrable (integrandD (φ z₀) (a z₀) (φ' z₀) (a' z₀) h) volume :=
    h4.mono' h3.aestronglyMeasurable (Eventually.of_forall (hbound z₀ (mem_ball_self hε)))
  refine ⟨∫ ξ, integrandD (φ z₀) (a z₀) (φ' z₀) (a' z₀) h ξ,?_,fun x => ?_⟩
  · refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z => integrand (φ z) (a z) h)
      (F' := fun z ξ => integrandD (φ z) (a z) (φ' z) (a' z) h ξ) (ball_mem_nhds z₀ hε) ?_
      (d.integrand_integrable hQ h0 h1 fun θ => (h2 θ).1) h3.aestronglyMeasurable
      (Eventually.of_forall fun ξ z hz => hbound z hz ξ) h4
      (Eventually.of_forall fun ξ z hz => ?_)
    · filter_upwards [hφ,ha] with z h6 h7
      exact (integrand_measurable h6 h7 d.borel).aestronglyMeasurable
    · exact integrand_hasFDerivAt h ξ (fun θ => ((hball z hz).2 θ).1)
        fun θ => ((hball z hz).2 θ).2
  · rw [ContinuousLinearMap.integral_apply h5]
    simp only [integrandD_apply]
    refine integral_add (f := integrand (φ z₀) (fun θ => a' z₀ θ x) h)
      (g := integrand (φ z₀) (fun θ => (Complex.I * (φ' z₀ θ x : ℂ)) • a z₀ θ) (radiusMul h)) ?_ ?_
    · refine d.integrand_integrable (C := C * ‖x‖) hQ h0 ?_ fun θ => ?_
      · exact (ContinuousLinearMap.apply ℝ V x).continuous.comp_stronglyMeasurable ha'
      · exact (a' z₀ θ).le_of_opNorm_le (h2 θ).2.2 x
    · refine (d.radiusMul hQ).integrand_integrable (C := C * ‖x‖ * C) hQ h0 ?_ fun θ => ?_
      · refine StronglyMeasurable.smul ?_ h1
        have h6 : StronglyMeasurable fun θ => φ' z₀ θ x :=
          (ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_stronglyMeasurable hφ'
        exact (measurable_const.mul (Complex.measurable_ofReal.comp
          h6.measurable)).stronglyMeasurable
      · rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
        exact mul_le_mul ((φ' z₀ θ).le_of_opNorm_le (h2 θ).2.1 x) (h2 θ).1 (norm_nonneg _)
          (mul_nonneg hC (norm_nonneg _))

end Derivative

end Curvature.Aggregation.Spectral
