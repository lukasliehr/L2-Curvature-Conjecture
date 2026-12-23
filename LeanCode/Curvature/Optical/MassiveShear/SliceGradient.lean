import Curvature.Optical.CutTrace.Leaf
import Curvature.Optical.Massive.Graph.Perturbation.Coefficients

/-!
# The covariant gradient at order minus one half on one plane

For `st:fd116-2:incoming`. Functions with bounds in `H^{1/2} ∩ L⁴` have a covariant gradient in the
frame with bounds in `H^{-1/2}`. The frame is a bounded coefficient with small gradient in `L²` and
its connection is small in `L⁴`, so neither the graph of the block nor its smallness is needed.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Optical.MassiveShear

open CutTrace (Coefficient LeafBound Weak multiplierCost product_negative)
open Function (update)
open Massive (Small)
open Massive.Graph.Perturbation (entry_gradient frame_derivative frame_error nonneg spin_bound)
open Sharp (X)
open Sharp.Frame (Word)
open Sobolev (axis)

variable {C₀ h η : ℝ} (P : Small C₀ h η)

/-- The entries of the frame are coefficients with a uniform bound. -/
theorem frame_coefficient (i j : Fin 2) : Coefficient (fun x => P.e x i j) 2 := by
  refine ⟨(contDiff_piLp 2).mp (P.regular i) j,fun x => ?_,?_⟩
  · have h₁ := frame_error P i j x
    have h₂ : |(axis i : X) j| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      refine (PiLp.norm_apply_le (axis i : X) j).trans ?_
      simp [axis]
    have h₃ := abs_add_le (P.e x i j - (axis i : X) j) ((axis i : X) j)
    rw [sub_add_cancel] at h₃
    linarith [P.small_le]
  · have he : fderiv ℝ (fun x => P.e x i j - (axis i : X) j) = fderiv ℝ (fun x => P.e x i j) :=
      funext fun x => fderiv_sub_const _
    rw [← he]
    exact (frame_derivative P i j).trans (ENNReal.ofReal_le_ofReal (by linarith [P.small_le]))

/-- The connection of the frame is bounded in `L⁴`. -/
theorem omega_four (i j k : Fin 2) :
    eLpNorm (fun x => P.omega x (P.e x i) j k) 4 volume ≤ ENNReal.ofReal 1 := by
  have h₀ : eLpNorm (fun x => Massive.spin P.toPlane x i) 4 volume ≤ ENNReal.ofReal 1 :=
    (spin_bound P i).trans (ENNReal.ofReal_le_ofReal (by linarith [P.small_le]))
  have h₁ (x : X) : P.omega x (P.e x i) 1 0 = Massive.spin P.toPlane x i := rfl
  refine (eLpNorm_mono fun x => ?_).trans h₀
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← h₁ x]
  have hs (a : Fin 2) : P.omega x (P.e x i) a a = 0 := by
    linarith [P.omega_skew x (P.e x i) a a]
  fin_cases j <;> fin_cases k
  · change |P.omega x (P.e x i) 0 0| ≤ _
    rw [hs,abs_zero]
    exact abs_nonneg _
  · change |P.omega x (P.e x i) 0 1| ≤ _
    rw [P.omega_skew x (P.e x i) 0 1,abs_neg]
  · exact le_rfl
  · change |P.omega x (P.e x i) 1 1| ≤ _
    rw [hs,abs_zero]
    exact abs_nonneg _

/-- The constant of the covariant gradient at order minus one half. -/
def halfCost (r : ℕ) : ℝ := 2 * multiplierCost 2 + 2 * r

theorem halfCost_nonneg (r : ℕ) : 0 ≤ halfCost r :=
  add_nonneg (mul_nonneg zero_le_two (CutTrace.multiplierCost_nonneg zero_le_two))
    (mul_nonneg zero_le_two (Nat.cast_nonneg r))

variable {P}

/-- The covariant gradient of a list with `H^{1/2} ∩ L⁴` bounds has `H^{-1/2}` bounds. -/
theorem gradient_half {r : ℕ} {f : Word r → X → ℝ} {B : ℝ} (hf : ∀ w, LeafBound (f w) B)
    (i : Fin 2) (w : Word r) : Weak (-(1/2)) (fun x => fderiv ℝ (f w) x (P.e x i) -
      ∑ k, ∑ j, P.omega x (P.e x i) j (w k) * f (update w k j) x) (halfCost r * B) := by
  have hB : 0 ≤ B := (hf w).half.nonneg
  have h₁ (j : Fin 2) := ((hf w).half.half_derivative (hf w).smooth j).coeff
    (frame_coefficient P i j) (.inr rfl)
  have h₂ (k : Fin r) (j : Fin 2) := product_negative (P.omega_smooth i j (w k)).continuous
    (hf (update w k j)).smooth.continuous zero_le_one hB (omega_four P i j (w k))
      (hf (update w k j)).four
  have he := (Weak.sum₂ h₁).sub (Weak.sum fun k => Weak.sum₂ (h₂ k))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hd (x : X) : fderiv ℝ (f w) x (P.e x i) =
      ∑ j, P.e x i j * fderiv ℝ (f w) x (axis j) := by
    conv_lhs => rw [← Sobolev.sum_coord_axis (P.e x i)]
    simp only [map_sum,map_smul,smul_eq_mul]
  simp only [hd]
  refine he.mono (le_of_eq ?_)
  rw [halfCost]
  ring

end Curvature.Optical.MassiveShear
