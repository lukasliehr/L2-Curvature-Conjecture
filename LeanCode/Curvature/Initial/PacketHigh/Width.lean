import Curvature.Initial.ScalarPacket.Basic

/-!
# Width for angular freezing in the high shell

The width used here depends only on the two dyadic indices k,l.
It has no effect on the earlier choices in the band estimates.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PacketHigh
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input Word)
open Bounds (Bounded)
open ScalarAssembly (Partitions band BallSupport extended P6 Symbol block pair)
open ScalarPacket (Band High flux leading one)
open SmoothProfile (Sizes)
open Optical.NormalData (plus)
open WordDerivatives (amplitude)
open ScalarSigns (timesRadius timesRadius_ae)
open Sobolev (classicalGradient axis)
open ShellIntegration (Shell)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {j k l : ℕ}

def width (k l : ℕ) := (√((2:ℝ)^k) * 2^l)⁻¹

theorem width_mem (k l : ℕ) : width k l ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold width; positivity,inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ (by norm_num)))⟩

theorem first (h : k + 6*l ≤ j) :
    ((2:ℝ)^j)⁻¹ * 2^k ≤ ((2:ℝ)^l)⁻¹ := by
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ (by positivity),
    ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem second (h : k + 6*l ≤ j) :
    ((2:ℝ)^j * width k l ^ 2)^(-(1/4:ℝ)) ≤ ((2:ℝ)^l)⁻¹ := by
  have he : ((2:ℝ)^l)^4 ≤ 2^j * width k l ^ 2 := by
    rw [width,inv_pow,mul_pow,Real.sq_sqrt (by positivity),← div_eq_mul_inv,
      le_div_iff₀ (by positivity),← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) he (by norm_num :
    -(1/4:ℝ) ≤ 0)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity)]
  norm_num [Real.rpow_neg_one]

theorem third (k l : ℕ) : width k l * √((2:ℝ)^k) = ((2:ℝ)^l)⁻¹ := by
  rw [width,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

theorem bracket {B C X m d : ℝ} (h : k + 6*l ≤ j) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hx : 0 ≤ X) (hm : 0 ≤ m) (_hd : 0 ≤ d)
    (hu : m ≤ B*X) (hv : d ≤ C * 2^k * X) :
    ((2:ℝ)^j)⁻¹ * d + (2^j * width k l ^ 2)^(-(1/4:ℝ)) * m +
        width k l * √m * √d ≤
      (C + B + √(C*B)) * ((2:ℝ)^l)⁻¹ * X := by
  have hw := (width_mem k l).1
  have h₁ : ((2:ℝ)^j)⁻¹ * d ≤ ((2:ℝ)^l)⁻¹ * (C*X) := by
    refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ ((2:ℝ)^j)⁻¹)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (first h) (by positivity))
  have h₂ := mul_le_mul (second h) hu hm (by positivity)
  have h₃ : width k l * √m * √d ≤ ((2:ℝ)^l)⁻¹ * (√(C*B)*X) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) hw.le)
      (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_assoc,← Real.sqrt_mul (by positivity),
      show B*X*(C*2^k*X) = 2^k*(C*B*X^2) by ring,Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity : 0 ≤ C*B),Real.sqrt_sq hx,← mul_assoc,third]
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

end Curvature.Initial.PacketHigh
