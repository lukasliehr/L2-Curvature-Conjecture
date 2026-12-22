import Curvature.Sharp.EnvelopeSum
import Curvature.Interpolation.Constant
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Off-diagonal comparison of two Hilbert resolutions

For `st:sharp-b:offdiag` the high-output direction uses the
boundedness of the component map on the extended half-order norms.
The other direction uses exactly the same bound for its adjoint.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Sharp.OffDiagonal

open Curvature.Interpolation (c)

def D : ℝ := max (max 2 (√(c (1/2)) * (2:ℝ)^(5/4:ℝ)))
  (max (2 * c (1/2)^(-(1/2:ℝ))) ((2:ℝ)^(5/2:ℝ)))

theorem one_le_D : 1 ≤ D :=
  (by norm_num : (1:ℝ) ≤ 2).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem D_pos : 0 < D := zero_lt_one.trans_le one_le_D

def W (B : ℝ) (j k : ℕ) := ENNReal.ofReal B * envelopeKernel ((j:ℤ)-k)

theorem W_apply (B : ℝ) (j k : ℕ) :
    W B j k = ENNReal.ofReal B * ENNReal.ofReal ((2:ℝ)^(-|(j:ℝ)-k|/2)) := by
  rw [W,envelopeKernel_apply]
  push_cast
  rfl

theorem W_swap (B : ℝ) (j k : ℕ) : W B j k = W B k j := by
  rw [W_apply,W_apply,abs_sub_comm]

theorem W_column (B : ℝ) (k : ℕ) :
    ∑' j, W B j k ≤ ENNReal.ofReal B * ENNReal.ofReal (3+2*√2) := by
  unfold W
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (envelopeKernel_column k) _

def up (k : ℕ) := ENNReal.ofReal (D * (2:ℝ)^((k:ℝ)/2))
def down (j : ℕ) := ENNReal.ofReal (D * (2:ℝ)^(-((j:ℝ)/2)))

theorem decay {A : ℝ} (hA : 1 ≤ A) {j k : ℕ} (h : k ≤ j) :
    down j * ENNReal.ofReal A * up k = W (D^2*A) j k := by
  have hd := D_pos
  have ha := zero_lt_one.trans_le hA
  rw [W_apply,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),down,up,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),show -((j:ℝ)-k)/2 = -((j:ℝ)/2)+(k:ℝ)/2 by ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact congrArg ENNReal.ofReal (by ring)

structure Data (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  size : V → ℝ≥0∞
  band : ℕ → V →L[ℝ] V
  wide : ℕ → V →L[ℝ] V
  contract : ∀ j x, ‖band j x‖ₑ ≤ ‖x‖ₑ
  symmetric : ∀ j x y, ⟪band j x,y⟫ = ⟪x,band j y⟫
  wide_symmetric : ∀ j x y, ⟪wide j x,y⟫ = ⟪x,wide j y⟫
  restore : ∀ j x, wide j (band j x) = band j x
  sum : ∀ x, HasSum (fun j => band j x) x
  upper : ∀ j x, size (band j x) ≤ up j * ‖band j x‖ₑ
  lower : ∀ j x, ‖wide j x‖ₑ ≤ down j * size x

namespace Data
variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (P : Data V) (Q : Data Y)
    (U : V →L[ℝ] Y) {A : ℝ} (hA : 1 ≤ A)
    (hU : ∀ x, Q.size (U x) ≤ ENNReal.ofReal A * P.size x)

theorem restore_right (j : ℕ) (x : V) : P.band j (P.wide j x) = P.band j x := by
  apply ext_inner_right ℝ
  intro y
  rw [P.symmetric,P.wide_symmetric,P.restore,P.symmetric]

include hA hU in
theorem high {j k : ℕ} (h : k ≤ j) (x : V) :
    ‖Q.wide j (U (P.band k x))‖ₑ ≤ W (D^2*A) j k * ‖P.band k x‖ₑ := by
  refine (Q.lower j _).trans ((mul_le_mul_right ((hU _).trans
    (mul_le_mul_right (P.upper k _) _)) _).trans_eq ?_)
  rw [← mul_assoc,← mul_assoc,decay hA h]

variable [CompleteSpace V] [CompleteSpace Y]
    (had : ∀ y, P.size (U.adjoint y) ≤ ENNReal.ofReal A * Q.size y)

include hA had in
theorem low {j k : ℕ} (h : j ≤ k) (x : V) (y : Y) :
    ‖⟪Q.band j (U (P.band k x)),y⟫‖ₑ ≤ W (D^2*A) j k * ‖P.band k x‖ₑ * ‖y‖ₑ := by
  have he : ⟪Q.band j (U (P.band k x)),y⟫ =
      ⟪P.band k x,P.wide k (U.adjoint (Q.band j y))⟫ := by
    rw [Q.symmetric,← ContinuousLinearMap.adjoint_inner_right,← P.wide_symmetric,P.restore]
  rw [he,← ofReal_norm,Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)).trans ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,ofReal_norm]
  have hw := (Q.high P U.adjoint hA had h y).trans
    (mul_le_mul_right (Q.contract j y) _)
  rw [W_swap] at hw
  exact (mul_le_mul_right hw _).trans_eq (by ac_rfl)

include hA hU had

theorem pointwise (j k : ℕ) (x : V) :
    ‖Q.band j (U (P.band k x))‖ₑ ≤ W (D^2*A) j k * ‖P.band k x‖ₑ := by
  rcases le_total k j with h|h
  · rw [← Q.restore_right]
    exact (Q.contract j _).trans (P.high Q U hA hU h x)
  let y := Q.band j (U (P.band k x))
  have hh := P.low Q U hA had h x y
  by_cases hy : y = 0
  · change ‖y‖ₑ ≤ _
    rw [hy,enorm_zero]
    exact zero_le
  have he : ‖⟪y,y⟫‖ₑ = ‖y‖ₑ * ‖y‖ₑ := by
    rw [real_inner_self_eq_norm_sq,Real.enorm_of_nonneg (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,sq]
  exact (ENNReal.mul_le_mul_iff_left (enorm_ne_zero.mpr hy) enorm_ne_top).mp (he.ge.trans hh)

theorem compare (x : V) (j : ℕ) :
    ‖Q.band j (U x)‖ₑ ≤ ∑' k, W (D^2*A) j k * ‖P.band k x‖ₑ := by
  have h := ((Q.band j).comp U).hasSum (P.sum x)
  exact h.enorm_le_of_bounded ENNReal.summable.hasSum (fun k => P.pointwise Q U hA hU had j k x)

end Data
end Curvature.Sharp.OffDiagonal
