import Curvature.Harmonic.FixedChart.Basic
import Curvature.Harmonic.Finish.Coefficient.Gradient
import Curvature.Measure.Dilation

/-!
# Dilation of ordered arrays

For `st:harmonic-a:interior-first`, the chain rule gives the same
scale factor for every slot at a fixed order. The integral calculation
is in extended norms and does not assume finiteness.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic

open Atlas Sobolev Extension.Ball.Density
open RicciCoordinates (Mat)
open Sobolev.Ball (region)
open FixedChart (MetricField measure)

local notation "I" => 𝓘(ℝ, X)

namespace InteriorFirst

variable {r t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smul_ball (hr : 0 < r) (t : ℝ) :
    (fun z : X => r • z) '' ball 0 t = ball 0 (r*t) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr
  · intro hy
    refine ⟨r⁻¹ • y,?_,smul_inv_smul₀ hr.ne' _⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ hr]
    exact mem_ball_zero_iff.mp hy

theorem norm_scaled (hr : 0 < r) (p : ℝ≥0∞) (hp : p ≠ 0) (hp' : p ≠ ⊤)
    (j : ℕ) (f : X → E) (t : ℝ) :
    eLpNorm ((r^j) • (fun x : X => f (r • x))) p (measure 0 t) =
      ENNReal.ofReal (r ^ ((j:ℝ) - 3/p.toReal)) * eLpNorm f p (measure 0 (r*t)) := by
  have he := dilation_lintegral volume (0 : X) hr (ball 0 t) (fun x => ‖f x‖ₑ ^ p.toReal)
  simp only [zero_add,smul_ball hr,show Module.finrank ℝ X = 3 by simp [X]] at he
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by positivity),FixedChart.measure,FixedChart.measure,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp',
    he,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← mul_assoc,
    ENNReal.ofReal_rpow_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity)]
  have hid : (r^j) * ((r^3)⁻¹)^(1/p.toReal) = r^((j:ℝ) - 3/p.toReal) := by
    rw [show (j:ℝ) - 3/p.toReal = (j:ℝ) + (3:ℝ) * -(1/p.toReal) by ring,
      Real.rpow_add hr,Real.rpow_natCast,Real.rpow_mul hr.le,Real.rpow_neg (by positivity),
      Real.inv_rpow (by positivity)]
    norm_num
  rw [hid]

def deviation (r : ℝ) (G : MetricField) : MetricField :=
  (fun x => G (r • x)) - 1

theorem first_scaled (G : MetricField) (r : ℝ) :
    D₁ (deviation r G) = r • (fun x : X => D₁ G (r • x)) := by
  rw [deviation,Finish.D₁_sub_one]
  funext x
  rw [D₁,fderiv_comp_smul]
  rfl

theorem second_dilation (G : X → E) (r : ℝ) :
    D₂ (fun x : X => G (r • x)) = (r^2) • (fun x : X => D₂ G (r • x)) := by
  have he : fderiv ℝ (fun x : X => G (r • x)) = r • (fun x : X => fderiv ℝ G (r • x)) :=
    funext fun _ => fderiv_comp_smul _
  funext x
  rw [D₂,he,fderiv_const_smul_field (𝕜 := ℝ) (f := fun z : X => fderiv ℝ G (r • z)) r,Pi.smul_apply,fderiv_comp_smul,sq,mul_smul]
  rfl

theorem second_scaled (G : MetricField) (r : ℝ) :
    D₂ (deviation r G) = (r^2) • (fun x : X => D₂ G (r • x)) := by
  rw [deviation,Finish.D₂_sub_one]
  exact second_dilation G r

theorem second_two (hr : 0 < r) (G : MetricField) (t : ℝ) :
    eLpNorm (D₂ (deviation r G)) 2 (measure 0 t) =
      ENNReal.ofReal (√r) * eLpNorm (D₂ G) 2 (measure 0 (r*t)) := by
  rw [second_scaled,norm_scaled hr 2 (by norm_num) (by norm_num),
    show ((2:ℕ):ℝ) - 3/(2:ℝ≥0∞).toReal = 1/2 by norm_num,Real.sqrt_eq_rpow]

theorem first_six (hr : 0 < r) (G : MetricField) (t : ℝ) :
    eLpNorm (D₁ (deviation r G)) 6 (measure 0 t) =
      ENNReal.ofReal (√r) * eLpNorm (D₁ G) 6 (measure 0 (r*t)) := by
  have hh := norm_scaled hr 6 (by norm_num) (by norm_num) 1 (D₁ G) t
  rw [first_scaled,Real.sqrt_eq_rpow]
  rw [pow_one,show ((1:ℕ):ℝ) - 3/(6:ℝ≥0∞).toReal = 1/2 by norm_num] at hh
  exact hh

theorem first_two (hr : 0 < r) (G : MetricField) (t : ℝ) :
    eLpNorm (D₁ (deviation r G)) 2 (measure 0 t) =
      ENNReal.ofReal (r ^ (-1/2:ℝ)) * eLpNorm (D₁ G) 2 (measure 0 (r*t)) := by
  simpa only [first_scaled,pow_one,
    show ((1:ℕ):ℝ) - 3/(2:ℝ≥0∞).toReal = -1/2 by norm_num] using
    norm_scaled hr 2 (by norm_num) (by norm_num) 1 (D₁ G) t

theorem value_two (hr : 0 < r) (G : MetricField) (t : ℝ) :
    eLpNorm (deviation r G) 2 (measure 0 t) =
      ENNReal.ofReal (r ^ (-3/2:ℝ)) * eLpNorm (G-1) 2 (measure 0 (r*t)) := by
  have hh := norm_scaled hr 2 (by norm_num) (by norm_num) 0 (G-1) t
  rw [pow_zero,one_smul,show ((0:ℕ):ℝ) - 3/(2:ℝ≥0∞).toReal = -3/2 by norm_num] at hh
  have he : deviation r G = (fun x : X => (G-1) (r • x)) := by ext; rfl
  rw [he]
  exact hh

end InteriorFirst
end Curvature.Harmonic
