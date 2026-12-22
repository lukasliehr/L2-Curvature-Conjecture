import Curvature.FIO.Coercivity.Model
import Curvature.FIO.Coercivity.Gap

/-!
# The scalar first row and the order-zero defect

Lemma 26.11 (`st:fd028-2:coercivity`). Apply the coordinate
identity to the angle multiple of the input and commute the
bounded cosine multiplier with the radius. Summing these three
identities produces an L² witness for the derivative of P.
The gap estimate then controls the error at order zero.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ComplexConjugate
noncomputable section

namespace Curvature.FIO.Coercivity
open Initial.Inversion (Band Dstar)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


namespace Model
variable {τ : ℝ} (a : Model τ)

theorem position_split (f : Dstar) :
    a.P f = (∑ j, cosine j (a.coreF (angle j f))) + a.Eout f := by
  calc
    _ = ∑ j, cosine j (cosine j (a.P f)) := (sum_cosine _).symm
    _ = _ := by
      simp only [a.coordinate,map_add,Finset.sum_add_distrib,a.Eout_apply]
      rfl

theorem position_coord (j : Fin 3) (f : Dstar) :
    Radial (cosine j (a.coreF (angle j f)))
      (a.coreF (angle j (angle j (r f))) + (a.E j).map (angle j (r f))) := by
  have he := cosine_radial j (a.radial (angle j f))
  rw [← angle_r,a.coordinate] at he
  exact he

def P₁ (f : Dstar) := a.coreF (r f) + a.Ein (r f) + a.Eout₁ f

theorem position_radial (f : Dstar) : Radial (a.P f) (a.P₁ f) := by
  have hs := Radial.sum fun j => a.position_coord j f
  rw [Finset.sum_add_distrib,← map_sum,sum_angle,← a.Ein_apply] at hs
  rw [a.position_split,P₁]
  exact hs.add (a.Eout_radial f)

theorem P₁_error (f : Dstar) : ‖a.P₁ f - a.F (r f).val‖ ≤ 6 * τ * ‖(r f).val‖ := by
  change ‖a.coreF (r f) + a.Ein (r f) + a.Eout₁ f - a.coreF (r f)‖ ≤ _
  rw [add_assoc,add_sub_cancel_left]
  refine (norm_add_le ..).trans ((add_le_add (a.Ein_bound _) (a.Eout₁_bound f)).trans_eq ?_)
  ring

def Z : Dstar →ₗ[ℂ] Scalar := a.P - a.coreF - a.Ein

def T (f : Dstar) := a.Eout f - a.Ein f
def T₁ (f : Dstar) := a.Eout₁ f - a.Ein₁ f

theorem Z_bounded : ∃ C : ℝ, ∀ f, ‖a.Z f‖ ≤ C * ‖f.val‖ := by
  refine ⟨√3 * (√(5/4) + τ) + √(5/4) + 3*τ,fun f => ?_⟩
  rw [add_mul,add_mul]
  change ‖a.P f - a.F f.val - a.Ein f‖ ≤ _
  exact (norm_sub_le ..).trans
    (add_le_add ((norm_sub_le ..).trans (add_le_add (a.P_bound f) (a.F_bound f.val))) (a.Ein_bound f))

theorem T_radial (f : Dstar) : Radial (a.T f) (a.T₁ f) :=
  (a.Eout_radial f).sub (a.Ein_radial f)

theorem Z_radial (f : Dstar) : Radial (a.Z f) (a.T₁ f - a.Z (r f)) := by
  have hs := ((a.position_radial f).sub (a.radial f)).sub (a.Ein_radial f)
  have he : a.P₁ f - a.P (r f) - a.Ein₁ f = a.T₁ f - a.Z (r f) := by
    simp only [P₁,T₁,Z,LinearMap.sub_apply]
    abel
  rw [he] at hs
  exact hs

theorem Z_error (f : Dstar) : ‖a.Z f‖ ≤ 3 * τ * ‖f.val‖ := by
  refine gap_bound a.Z a.T a.T₁ a.Z_bounded a.T_radial a.Z_radial a.nonneg ?_ ?_ f
  · intro g
    refine (norm_sub_le ..).trans ((add_le_add (a.Eout_bound g) (a.Ein_bound g)).trans_eq ?_)
    ring
  · intro g
    refine (norm_sub_le ..).trans ((add_le_add (a.Eout₁_bound g) (a.Ein₁_bound g)).trans_eq ?_)
    ring

theorem P_error (f : Dstar) : ‖a.P f - a.F f.val‖ ≤ 6 * τ * ‖f.val‖ := by
  have he : a.P f - a.F f.val = a.Z f + a.Ein f :=
    (sub_add_cancel (a.P f - a.F f.val) (a.Ein f)).symm
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add (a.Z_error f) (a.Ein_bound f)).trans_eq ?_)
  ring

def Q : Dstar →ₗ[ℂ] Scalar := a.coreF + a.L.map
def Q₁ (f : Dstar) := a.P (r f) + a.L.derivative f

theorem velocity_radial (f : Dstar) : Radial (a.Q f) (a.Q₁ f) :=
  (a.radial f).add (a.L.radial f)

theorem Q_error (f : Dstar) : ‖a.Q f - a.F f.val‖ ≤ (τ + 1/16) * ‖f.val‖ := by
  change ‖a.F f.val + a.L.map f - a.F f.val‖ ≤ _
  rw [add_sub_cancel_left]
  exact a.L.small f

theorem Q₁_error (f : Dstar) : ‖a.Q₁ f - a.F (r f).val‖ ≤ (7*τ + 1/16) * ‖(r f).val‖ := by
  rw [Q₁,add_sub_right_comm]
  refine (norm_add_le ..).trans ((add_le_add (a.P_error (r f)) (a.L.small₁ f)).trans_eq ?_)
  ring

end Model
end Curvature.FIO.Coercivity
