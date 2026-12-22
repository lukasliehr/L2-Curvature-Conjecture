import Curvature.Initial.SelectedErrors.Angular

/-!
# Packet error bounds for the selected phase

The plus-phase geometry uses the same normal, lapse, and angular
frame as the Cartesian arrays in the seven-term error norm.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedErrors
open Angular (Sphere Space planeAt)
open AngularChain (d)
open CapArea (frame)
open Sobolev (Gradient)
open PacketInput (Parameters Base H2real)
open DiagonalCaps (Geometry H1real)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε C : ℝ} {D : Base P ε}

namespace Data
variable (h : Data D C) (hb : budget C ≤ P.C)

include h hb

theorem normal_bound (w : Sphere) (x : Space) :
    D.geometry.dNLength w x ≤ P.C := by
  have hh := (h.derivative w x).trans (h.small hb)
  refine (normal_length D w x).trans ?_
  have h₂ : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  refine (mul_le_mul h₂ (add_le_add h₂ hh) (by positivity) (by norm_num)).trans ?_
  unfold budget at hb
  linarith only [hb,h.one]

theorem g2 : D.geometry.G2 ε P.C := by
  refine ⟨fun w => ?_,fun w => ?_,fun w => ?_⟩ <;> rw [eLpNorm_exponent_top]
  · have hh : ENNReal.ofReal ((1:ℝ)/2) = 1/2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
    rw [← hh]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (h.value w x).trans ((h.small hb).trans (by norm_num))
  · refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
    rw [← D.angularLapse_length,Real.norm_of_nonneg (norm_nonneg _)]
    exact (h.lapse w x).trans (h.scaled hb)
  refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ D.geometry.dNLength w x from Real.sqrt_nonneg _)]
  exact h.normal_bound hb w x

theorem result : D.geometry.G2 ε P.C ∧ (∀ w, D.errors w ≤ ENNReal.ofReal (P.C * ε)) ∧
    ∀ w x, D.hessianLength w x ≤ P.C :=
  ⟨h.g2 hb,h.estimates hb,h.hessian_bound hb⟩

end Data

end Curvature.Initial.SelectedErrors
