import Curvature.FIO.Oscillation.Continuity
import Curvature.FIO.Oscillation.Shifted

/-!
# Frequency differences in the scalar Gram kernel

For `fio:oscillation`, the compact test is the particular case of
the phase difference with second frequency zero. The same choice of
constant handles both signs and every cutoff, including infinity.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch.Data
open Initial.PhaseExponential (e)
open Initial.Differentiate (normalization)

variable (d : Data) (χ : X → ℝ)

set_option maxHeartbeats 440000

variable {A : ℝ}
    (hx : ∀ (σ : Sign) (N : Scale) (x ξ ζ : X),
      ‖fderiv ℝ (fun y => d.V σ N y ξ) x - fderiv ℝ (fun y => d.V σ N y ζ) x‖ ≤
        d.κ * ‖ξ-ζ‖)
    (hh : ∀ (σ : Sign) (N : Scale) (j : ℕ), j ≤ 8 → ∀ x ξ ζ : X,
      ‖iteratedFDeriv ℝ j (fun y => d.V σ N y ξ) x -
        iteratedFDeriv ℝ j (fun y => d.V σ N y ζ) x‖ ≤ A * ‖ξ-ζ‖)

include hx hh

theorem difference_bound {u : X → ℂ} (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : Sign) (N : Scale) (ξ ζ : X),
      ‖Oscillation.integral (fun x => d.Φ σ N x ξ - d.Φ σ N x ζ) u‖ ≤
        C * ((1+‖ξ-ζ‖)^7)⁻¹ := by
  obtain ⟨C,hC,h⟩ := Oscillation.shifted_decay hu hk A
  refine ⟨C,hC,?_⟩
  intro σ N ξ ζ
  let V := fun ξ x => d.V σ N x ξ
  have hs (η) : ContDiff ℝ ∞ (V η) := d.smooth_V_x σ N η
  have he : (fun x => d.Φ σ N x ξ - d.Φ σ N x ζ) =
      fun x => ⟪x,ξ-ζ⟫ + (V ξ - V ζ) x := by
    funext x
    simp only [Φ,V,Pi.sub_apply,inner_sub_right]
    ring
  rw [he]
  refine h (ξ-ζ) (V ξ - V ζ) ((hs ξ).sub (hs ζ)) ?_ ?_
  · intro x
    rw [fderiv_sub ((hs ξ).differentiable (by simp) x) ((hs ζ).differentiable (by simp) x)]
    exact (hx σ N x ξ ζ).trans (mul_le_mul_of_nonneg_right d.κ_lt.le (norm_nonneg _))
  · intro j hj x
    have hc (η) : ContDiff ℝ j (V η) :=
      (hs η).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
    rw [iteratedFDeriv_sub (hc ξ) (hc ζ),Pi.sub_apply]
    exact hh σ N j hj x ξ ζ

theorem test_bound_of_estimates {u : X → ℂ} (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : Sign) (N : Scale) (ξ : X),
      ‖d.testIntegral σ N u ξ‖ ≤ C * ((1+‖ξ‖)^7)⁻¹ := by
  have hv : ContDiff ℝ ∞ (fun x => star (u x)) := Complex.conjCLE.contDiff.comp hu
  obtain ⟨C,hC,h⟩ := d.difference_bound hx hh hv (hk.comp_left (star_zero ℂ))
  refine ⟨C,hC,fun σ N ξ => ?_⟩
  simpa only [testIntegral,Oscillation.integral,Φ_zero,sub_zero] using h σ N ξ 0

omit hx hh in
theorem flat_bound {u : X → ℂ} (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : X, ‖Oscillation.integral (fun x => ⟪x,ξ⟫) u‖ ≤
        C * ((1+‖ξ‖)^7)⁻¹ := by
  obtain ⟨C,hC,h⟩ := Oscillation.shifted_decay hu hk 0
  refine ⟨C,hC,fun ξ => ?_⟩
  have he := h ξ (fun _ => 0) contDiff_const
    (fun _ => by rw [fderiv_const_apply,norm_zero]; positivity)
    (fun _ _ _ => by simp)
  simpa only [add_zero] using he

omit hx hh in
theorem gram_split (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (σ : Sign) (N : Scale) {ξ ζ : X} (hξ : ξ ≠ 0) (hζ : ζ ≠ 0) :
    let u := fun x => (χ x : ℂ)
    d.gram χ σ N ξ ζ = (normalization : ℂ)^2 *
      (Oscillation.integral (fun x => d.Φ σ N x ξ - d.Φ σ N x ζ) u -
        Oscillation.integral (fun x => ⟪x,ξ-ζ⟫) u) := by
  intro u
  have hu : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp hχ
  have hku : HasCompactSupport u := hk.comp_left Complex.ofReal_zero
  have h₁ := Oscillation.integrable ((d.smooth_x σ N ξ).sub (d.smooth_x σ N ζ)) hu hku
  have h₂ := Oscillation.integrable (P := fun x => ⟪x,ξ-ζ⟫)
    (contDiff_id.inner ℝ contDiff_const) hu hku
  rw [d.gram_eq χ σ N hξ hζ,Oscillation.integral,Oscillation.integral,← integral_sub h₁ h₂]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun x => ?_))
  dsimp only [u]
  ring

theorem gram_bound_of_estimates (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : Sign) (N : Scale) (ξ ζ : X),
      ‖d.gram χ σ N ξ ζ‖ ≤ C * ((1+‖ξ-ζ‖)^7)⁻¹ := by
  let u := fun x => (χ x : ℂ)
  have hu : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp hχ
  have hku : HasCompactSupport u := hk.comp_left Complex.ofReal_zero
  obtain ⟨C,hC,h⟩ := d.difference_bound hx hh hu hku
  obtain ⟨B,hB,hb⟩ := flat_bound hu hku
  let r := ‖(normalization : ℂ)^2‖
  have hr : 0 ≤ r := norm_nonneg _
  refine ⟨1 + r * (C+B),by positivity,?_⟩
  intro σ N ξ ζ
  by_cases hz : ξ = 0 ∨ ζ = 0
  · rw [gram,if_pos hz,norm_zero]
    positivity
  obtain ⟨hξ,hζ⟩ := not_or.mp hz
  rw [d.gram_split χ hχ hk σ N hξ hζ,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add (h σ N ξ ζ) (hb (ξ-ζ)))) hr).trans ?_
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end Curvature.FIO.Branch.Data
