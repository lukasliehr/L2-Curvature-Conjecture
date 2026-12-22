import Curvature.Initial.CauchyRows.Lift
import Curvature.FIO.Coercivity

/-!
# Coefficient and row data for the Cauchy map

Definition `st:fd091-1:rows` and the coefficient identifications in
`st:fd091-1:energy`. The two row bounds control the sum norms on the
given first-order source and target. The specialization to the
coercivity theorem is separate from the arbitrary-radius definition.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.CauchyRows.Rows
open Parabolic.Graph (Field)
open FIO (Scalar H G H₁ X₁)
open Inversion (Inputs Data Seed values derivatives initial sourceEquiv targetEquiv)

variable {g gbar : Field} {u : Seed} {R₀ B : ℝ} {D : Data g gbar u R₀}
    (a : Rows D B)

/-- The restriction on the mixed sum norms of the inversion setting. -/
def restriction : Inversion.X₁ ≃ₗ[ℂ] Inversion.Y₁ :=
  (sourceEquiv.symm.trans a.A₁.toLinearEquiv).trans targetEquiv

theorem restriction_value (x : Inversion.X₁) :
    (a.restriction x).val.fst = a.A x.val.fst := by
  obtain ⟨z,rfl⟩ := sourceEquiv.surjective x
  have he : a.restriction (sourceEquiv z) = targetEquiv (a.A₁ z) := by
    change targetEquiv (a.A₁ (sourceEquiv.symm (sourceEquiv z))) = _
    rw [sourceEquiv.symm_apply_apply]
  rw [he]
  exact a.compatible z

set_option maxHeartbeats 550000 in
theorem restriction_forward (x : Inversion.X₁) : ‖a.restriction x‖ ≤ B * ‖x‖ := by
  obtain ⟨z,rfl⟩ := sourceEquiv.surjective x
  change ‖targetEquiv (a.A₁ (sourceEquiv.symm (sourceEquiv z)))‖ ≤ _
  simp only [sourceEquiv.symm_apply_apply,Inversion.target_norm,Inversion.source_norm,a.compatible,mul_add]
  exact add_le_add (a.forward _) (a.forward_first _)

set_option maxHeartbeats 550000 in
theorem restriction_inverse (y : Inversion.Y₁) : ‖a.restriction.symm y‖ ≤ B * ‖y‖ := by
  obtain ⟨z,rfl⟩ := targetEquiv.surjective y
  change ‖sourceEquiv (a.A₁.symm (targetEquiv.symm (targetEquiv z)))‖ ≤ _
  simp only [targetEquiv.symm_apply_apply,Inversion.source_norm,Inversion.target_norm,
    a.inverse_compatible,mul_add]
  exact add_le_add (a.inverse _) (a.inverse_first _)

def mixed : Inversion.X₁ ≃L[ℂ] Inversion.Y₁ :=
  a.restriction.toContinuousLinearEquivOfBounds B B a.restriction_forward a.restriction_inverse

def ofCoercivity {D : Data g gbar u (3/2)} {d : FIO.Branch.Data} {τ : ℝ}
    (h : FIO.Coercivity.Hypotheses D d τ) : Rows D 4 where
  one := by norm_num
  A := h.A
  A₁ := h.A₁
  compatible := h.compatible
  realizes := h.realizes
  forward x := (h.base_bounds x).2.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  inverse y := (h.base_inverse y).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
  forward_first x := (h.derivative_bounds x).2
  inverse_first := h.derivative_inverse

end Curvature.Initial.CauchyRows.Rows
