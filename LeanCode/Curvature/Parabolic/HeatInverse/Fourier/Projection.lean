import Curvature.Parabolic.Fourier
import Curvature.Parabolic.HeatInverse.Model

/-!
# Frequency projections and their lifts to the domain

The cutoff is the indicator of λ ≤ n. Normalize the lift by n to
obtain the sharp two-order bound. Where the cutoff is nonzero,
positivity of λ ensures n > 0.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Parabolic.HeatInverse
open Sobolev (Domain Hs weight weight_pos Complexified)

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {s : ℝ}

namespace Spectral

def low (n : ℕ) (ξ : Domain d) : ℂ := if lambda ξ ≤ n then 1 else 0

theorem low_measurable (d n : ℕ) : Measurable (low (d := d) n) :=
  Measurable.ite (measurableSet_le (show Measurable (lambda (d := d)) by unfold lambda; fun_prop)
    measurable_const) measurable_const measurable_const

theorem low_real (n : ℕ) (ξ : Domain d) : low n (-ξ) = conj (low n ξ) := by
  unfold low lambda
  rw [norm_neg]
  split <;> simp

theorem low_symbol (s : ℝ) (d n : ℕ) : Multiplier s s (low (d := d) n) := by
  refine ⟨low_measurable ..,fun ξ => ?_⟩
  rw [sub_self,Real.rpow_zero,low]
  split <;> simp

def ratio (n : ℕ) (ξ : Domain d) : ℂ := (n:ℂ)⁻¹ * low n ξ

theorem ratio_symbol (s : ℝ) (d n : ℕ) : Multiplier s (s+2) (ratio (d := d) n) := by
  refine ⟨measurable_const.mul (low_measurable ..),fun ξ => ?_⟩
  rw [show s-(s+2) = -(2:ℝ) by ring,Real.rpow_neg (weight_pos _).le,Real.rpow_two,
    ← lambda_eq,ratio,low]
  split
  next h =>
    rw [mul_one,norm_inv,Complex.norm_natCast]
    exact inv_anti₀ (lambda_pos ξ) h
  next => rw [mul_zero,norm_zero]; exact inv_nonneg.mpr (lambda_pos _).le

def projection (s : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (n : ℕ) : Hs s d E →L[ℂ] Hs s d E := (low_symbol s d n).op E

def lift (s : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (n : ℕ) : Hs s d E →L[ℂ] Hs (s+2) d E :=
  (n:ℂ) • (ratio_symbol s d n).op E

theorem project_frequency (n : ℕ) (x : Hs s d E) :
    (projection s d E n x).frequency =ᵐ[volume] fun ξ => low n ξ • x.frequency ξ :=
  (low_symbol s d n).frequency x

theorem lift_frequency (n : ℕ) (x : Hs s d E) :
    (lift s d E n x).frequency =ᵐ[volume] fun ξ => low n ξ • x.frequency ξ := by
  rw [lift,smul_apply]
  refine (Hs.frequency_smul _ _).trans ?_
  filter_upwards [(ratio_symbol s d n).frequency x] with ξ hξ
  rw [Pi.smul_apply]
  change (n:ℂ) • ((ratio_symbol s d n).apply x).frequency ξ = _
  rw [hξ,ratio,← mul_smul,low]
  split
  next h =>
    have hc : (n:ℂ) ≠ 0 := by exact_mod_cast ((lambda_pos ξ).trans_le h).ne'
    rw [mul_inv_cancel_left₀ hc]
  next => simp

theorem lift_bound (n : ℕ) (x : Hs s d E) : ‖lift s d E n x‖ ≤ (n:ℝ) * ‖x‖ := by
  rw [lift,smul_apply,norm_smul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((ratio_symbol s d n).norm_apply_le x) (Nat.cast_nonneg _)

theorem contract (n : ℕ) (x : Hs s d E) : ‖projection s d E n x‖ ≤ ‖x‖ :=
  (low_symbol s d n).norm_apply_le x

theorem inclusion (n : ℕ) (x : Hs s d E) :
    Hs.lower (by linarith : s ≤ s+1)
      (Hs.lower (by linarith : s+1 ≤ s+2) (lift s d E n x)) = projection s d E n x := by
  rw [Hs.lower_trans]
  exact Hs.frequency_ext ((Hs.frequency_lower _ _).trans
    ((lift_frequency n x).trans (project_frequency n x).symm))

theorem lifted (n : ℕ) (x : Hs s d E) :
    lift s d E n (projection s d E n x) = lift s d E n x := by
  apply Hs.frequency_ext
  refine (lift_frequency n _).trans (EventuallyEq.trans ?_ (lift_frequency n x).symm)
  filter_upwards [project_frequency n x] with ξ hξ
  rw [hξ,low]
  split <;> simp

theorem middle_eq (n : ℕ) (x : Hs (s+1) d E) :
    Hs.lower (by linarith : s+1 ≤ s+2)
      (lift s d E n (Hs.lower (by linarith : s ≤ s+1) x)) = projection (s+1) d E n x := by
  apply Hs.frequency_ext
  refine ((Hs.frequency_lower _ _).trans (lift_frequency n _)).trans
    (EventuallyEq.trans ?_ (project_frequency n x).symm)
  filter_upwards [Hs.frequency_lower (by linarith : s ≤ s+1) x] with ξ hξ
  rw [hξ]

theorem laplace_commute (n : ℕ) (z : Hs (s+2) d E) :
    laplace s d E (lift s d E n (Hs.lower (by linarith : s ≤ s+1)
      (Hs.lower (by linarith : s+1 ≤ s+2) z))) = projection s d E n (laplace s d E z) := by
  rw [Hs.lower_trans]
  apply Hs.frequency_ext
  refine (laplace_frequency s _).trans (EventuallyEq.trans ?_ (project_frequency n _).symm)
  filter_upwards [lift_frequency n (Hs.lower (by linarith : s ≤ s+2) z),
    Hs.frequency_lower (by linarith : s ≤ s+2) z,laplace_frequency s z] with ξ h₁ h₂ h₃
  rw [h₁,h₂,h₃,smul_comm]

end Spectral
end Curvature.Parabolic.HeatInverse
