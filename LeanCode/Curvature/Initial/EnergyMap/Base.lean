import Curvature.Initial.Inversion
import Curvature.FIO.Weights
import Curvature.FIO.Homogeneous

/-!
# The energy identification for the Cauchy rows

Lemma `st:fd091-1:energy`, step 1. The energy space has its sum
norm, while the target has the Hilbert pair norm. Use the actual
onto isometry for the homogeneous position and the phase i for
the velocity, also when the position has no L² representative.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.EnergyMap
open Angular (Space)
open Sobolev (L2Class axis Hs)
open Sobolev.Homogeneous (Gradients)
open FIO (Scalar G H₁)
open FIO.Homogeneous (Dot First absolute Partials Hessian)
open FIO.Spectral (Energy energy_norm)
open FIO.Weights (pair pair_sq pair_surj)
open Inversion (values derivatives)

set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

theorem i_left (x : Scalar) : (-Complex.I) • Complex.I • x = x := by
  rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem i_right (x : Scalar) : Complex.I • (-Complex.I) • x = x := by
  rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

def identification : Energy ≃ₗ[ℂ] G where
  toFun z := pair (absolute z.fst) (Complex.I • z.snd)
  invFun y := WithLp.toLp 1 (absolute.symm (y 0),(-Complex.I) • y 1)
  left_inv z := by
    change WithLp.toLp 1 (absolute.symm (absolute z.fst),(-Complex.I) • Complex.I • z.snd) = z
    rw [absolute.symm_apply_apply,i_left]
    rfl
  right_inv y := by
    change pair (absolute (absolute.symm (y 0))) (Complex.I • (-Complex.I) • y 1) = y
    rw [absolute.apply_symm_apply,i_right,pair_surj]
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact map_add absolute _ _
    · exact smul_add _ _ _
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact map_smul absolute c _
    · exact smul_comm _ _ _

theorem identification_sq (z : Energy) :
    ‖identification z‖^2 = ‖z.fst‖^2 + ‖z.snd‖^2 := by
  change ‖pair (absolute z.fst) (Complex.I • z.snd)‖^2 = _
  rw [pair_sq,absolute.norm_map,norm_smul,Complex.norm_I,one_mul]

theorem identification_le (z : Energy) : ‖identification z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [identification_sq,WithLp.prod_norm_eq_of_L1]
  nlinarith [mul_nonneg (norm_nonneg z.fst) (norm_nonneg z.snd)]

theorem le_identification (z : Energy) : ‖z‖ ≤ √2 * ‖identification z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num),identification_sq,WithLp.prod_norm_eq_of_L1]
  nlinarith [sq_nonneg (‖z.fst‖ - ‖z.snd‖)]

def J₁ : Energy ≃L[ℂ] G :=
  identification.toContinuousLinearEquivOfBounds 1 (√2)
    (fun z => (identification_le z).trans_eq (one_mul _).symm)
    (fun y => (le_identification (identification.symm y)).trans_eq (by
      rw [identification.apply_symm_apply]))

theorem J₁_apply (z : Energy) : J₁ z = pair (absolute z.fst) (Complex.I • z.snd) := rfl
theorem J₁_inverse (y : G) : J₁.symm y =
    WithLp.toLp 1 (absolute.symm (y 0),(-Complex.I) • y 1) := rfl

theorem J₁_position (z : Energy) : J₁ z 0 = absolute z.fst := rfl
theorem J₁_velocity (z : Energy) : J₁ z 1 = Complex.I • z.snd := rfl
theorem J₁_le (z : Energy) : ‖J₁ z‖ ≤ ‖z‖ := identification_le _
theorem le_J₁ (z : Energy) : ‖z‖ ≤ √2 * ‖J₁ z‖ := le_identification _

theorem J₁_sq (z : Energy) :
    ‖J₁ z‖^2 = ‖z.fst.gradient‖^2 + ‖z.snd‖^2 := by
  rw [Sobolev.Homogeneous.DotH1.norm_gradient]
  exact identification_sq z

end Curvature.Initial.EnergyMap
