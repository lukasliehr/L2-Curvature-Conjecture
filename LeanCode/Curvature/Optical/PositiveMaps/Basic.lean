import Curvature.Optical.PositiveMaps.Spaces

/-!
# Smooth normalization on the positive quadratic domain
-/

open Filter Metric Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PositiveMaps
open Angular (Space)
open Einstein (Mat Sym symm)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


def AP (z : Input) := euclideanOperator (A z).val (P z)
def Q (z : Input) := ⟪P z,AP z⟫
def domain := {z : Input | 0 < Q z}
def Φ (z : Input) : Output :=
  out (l z * √(Q z)) (√(Q z))⁻¹ (-(√(Q z))⁻¹ • AP z) (√(Q z))

def comparison (Λ : ℝ) := {z : Input |
  (∀ v : Space, Λ⁻¹ * ‖v‖^2 ≤ ⟪v,euclideanOperator (A z).val v⟫ ∧
    ⟪v,euclideanOperator (A z).val v⟫ ≤ Λ * ‖v‖^2) ∧
  l z ∈ Icc (1/2:ℝ) 1 ∧ ‖P z‖ ∈ Icc (1/2:ℝ) 2}

theorem AP_smooth : ContDiff ℝ ∞ AP :=
  (operator.contDiff.comp matrix_smooth).clm_apply P_smooth

theorem Q_smooth : ContDiff ℝ ∞ Q := P_smooth.inner ℝ AP_smooth

theorem opened : IsOpen domain := isOpen_lt continuous_const Q_smooth.continuous

theorem sqrt_smooth : ContDiffOn ℝ ∞ (fun z => √(Q z)) domain :=
  Q_smooth.contDiffOn.sqrt fun _ hz => (show (0:ℝ) < _ from hz).ne'

theorem reciprocal_smooth : ContDiffOn ℝ ∞ (fun z => (√(Q z))⁻¹) domain :=
  sqrt_smooth.inv fun _ hz => (Real.sqrt_pos.mpr hz).ne'

theorem smooth : ContDiffOn ℝ ∞ Φ domain := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  let R := (WithLp.prodContinuousLinearEquiv 2 ℝ Space ℝ).symm
  let O := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ))
    (WithLp 2 (Space × ℝ))).symm
  have ha := L.contDiff.comp_contDiffOn
    ((l_smooth.contDiffOn.mul sqrt_smooth).prodMk reciprocal_smooth)
  have hb := R.contDiff.comp_contDiffOn
    ((reciprocal_smooth.neg.smul AP_smooth.contDiffOn).prodMk sqrt_smooth)
  exact O.contDiff.comp_contDiffOn (ha.prodMk hb)

end Curvature.Optical.PositiveMaps
