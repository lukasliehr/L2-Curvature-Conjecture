import Curvature.Fourier.TimeSlices.Tests

/-!
# An integrable Banach-valued function with weak derivative zero

Use arbitrary real tests and normalize a test of nonzero integral.
The separation argument is valid without a separability assumption
on the entire Banach space.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Fourier.TimeSlices
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h : ℝ → E}

omit [CompleteSpace E] in
theorem test_mul (hh : Integrable h (length a b)) (φ : 𝓓(window a b,ℝ)) :
    Integrable (fun t => φ t • h t) (length a b) :=
  hh.smul_of_top_right (φ.continuous.memLp_top_of_hasCompactSupport φ.hasCompactSupport _)

omit [CompleteSpace E] in
theorem deriv_test_mul (hh : Integrable h (length a b)) (φ : 𝓓(window a b,ℝ)) :
    Integrable (fun t => deriv φ t • h t) (length a b) := by
  simpa only [testD_time] using test_mul hh (Sobolev.testD [1] φ)

theorem weak_constant (hab : a < b) (hh : Integrable h (length a b))
    (hz : ∀ φ : 𝓓(window a b,ℝ), (∫ t, deriv φ t • h t ∂length a b) = 0) :
    ∃ c : E, h =ᵐ[length a b] fun _ => c := by
  obtain ⟨ψ,hψ⟩ := unit_test hab
  let c := ∫ t, ψ t • h t ∂length a b
  have he (φ : 𝓓(window a b,ℝ)) :
      (∫ t, φ t • h t ∂length a b) = (∫ t, φ t ∂length a b) • c := by
    let r := ∫ t, φ t ∂length a b
    have hu : (∫ t, (φ - r • ψ) t ∂length a b) = 0 := by
      change (∫ t, φ t - r • ψ t ∂length a b) = 0
      have hi := φ.continuous.integrable_of_hasCompactSupport (μ := length a b) φ.hasCompactSupport
      have hj := ψ.continuous.integrable_of_hasCompactSupport (μ := length a b) ψ.hasCompactSupport
      erw [integral_sub hi (hj.smul r)]
      simp only [Pi.smul_apply]
      rw [integral_smul,hψ,smul_eq_mul,mul_one]
      exact sub_self r
    obtain ⟨θ,hθ⟩ := primitive_test hab _ hu
    have ht := hz θ
    rw [hθ] at ht
    change (∫ t, (φ t - r • ψ t) • h t ∂length a b) = 0 at ht
    simp only [sub_smul,smul_assoc] at ht
    erw [integral_sub (test_mul hh φ) ((test_mul hh ψ).smul r),integral_smul] at ht
    exact sub_eq_zero.mp ht
  have hi : Integrable (fun _ => c) (length a b) := integrable_const _
  have h₀ : (fun t => h t - c) =ᵐ[length a b] 0 := by
    refine Sobolev.test_separation (Ω := window a b)
      (IntegrableOn.locallyIntegrableOn (hh.sub hi)) ?_
    intro φ
    change (∫ t, φ t • (h t - c) ∂length a b) = 0
    simp only [smul_sub]
    rw [integral_sub (test_mul hh φ) (test_mul hi φ),he,integral_smul_const,sub_self]
  exact ⟨c,h₀.mono fun _ hx => sub_eq_zero.mp hx⟩

end Curvature.Fourier.TimeSlices
