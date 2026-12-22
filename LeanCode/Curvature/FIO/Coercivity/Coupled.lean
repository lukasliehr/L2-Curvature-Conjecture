import Curvature.FIO.Coercivity.Position
import Curvature.FIO.Coercivity.Comparison
import Curvature.FIO.Weights

/-!
# Comparing the two signed columns with their scalar model

Lemma 26.11 (`st:fd028-2:coercivity`). The first coordinate
adds the differentiated positions and the second subtracts the
velocities. Both comparison estimates use the same sum-difference
bijection, with a different velocity error at order one.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ComplexConjugate
noncomputable section

namespace Curvature.FIO.Coercivity
open Initial.Inversion (Band Dstar)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


open Weights (Core pair base scale)

private theorem pair_error {p q s t a b : Scalar} {c d u v : ℝ}
    (hp : ‖p-a‖ ≤ c*u) (hq : ‖q-b‖ ≤ c*v) (hs : ‖s-a‖ ≤ d*u) (ht : ‖t-b‖ ≤ d*v) :
    ‖pair (p+q) (s-t) - pair (a+b) (a-b)‖^2 ≤
      2 * (c^2 + d^2) * (u^2+v^2) := by
  rw [pair_norm]
  change ‖p+q-(a+b)‖^2 + ‖s-t-(a-b)‖^2 ≤ _
  rw [add_sub_add_comm,sub_sub_sub_comm]
  have h₁ := (norm_add_le ..).trans (add_le_add hp hq)
  have h₂ := (norm_sub_le ..).trans (add_le_add hs ht)
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)).trans ?_
  nlinarith only [sq_nonneg (c*u - c*v),sq_nonneg (d*u - d*v)]

private theorem quarter {x y : H} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hc' : c ≤ 6/128) (hd' : d ≤ 15/128)
    (h : ‖x‖^2 ≤ 2*(c^2 + d^2)*‖y‖^2) : ‖x‖ ≤ 1/4 * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith only [pow_le_pow_left₀ hc hc' 2,pow_le_pow_left₀ hd hd' 2]

namespace Model
variable {τ : ℝ} (a b : Model τ)

def S₀ : Core →ₗ[ℂ] H :=
  let left := LinearMap.fst ℂ Dstar Dstar
  let ρ := LinearMap.snd ℂ Dstar Dstar
  pairMap (a.P.comp left + b.P.comp ρ) (a.Q.comp left - b.Q.comp ρ)

def S₁ (h : Core) := pair (a.P₁ h.1 + b.P₁ h.2) (a.Q₁ h.1 - b.Q₁ h.2)

theorem S₀_apply (h : Core) :
    a.S₀ b h = pair (a.P h.1 + b.P h.2) (a.Q h.1 - b.Q h.2) := rfl

theorem S_radial (h : Core) : Radius (a.S₀ b h) (a.S₁ b h) := by
  intro i
  fin_cases i
  · exact (a.position_radial h.1).add (b.position_radial h.2)
  · exact (a.velocity_radial h.1).sub (b.velocity_radial h.2)

def S : Core →ₗ[ℂ] X₁ := Weights.ofRadius (a.S₀ b) (a.S₁ b) (a.S_radial b)

theorem S_value (h : Core) : value (a.S b h) = a.S₀ b h := rfl
theorem S_radius (h : Core) : radius (a.S b h) = a.S₁ b h := rfl

theorem base_error_sq (h : Core) :
    ‖value (a.S b h) - a.J b (base h)‖^2 ≤
      2 * ((6*τ)^2 + (τ+1/16)^2) * ‖base h‖^2 := by
  rw [pair_norm (base h)]
  exact pair_error (a.P_error h.1) (b.P_error h.2) (a.Q_error h.1) (b.Q_error h.2)

theorem radius_error_sq (h : Core) :
    ‖radius (a.S b h) - a.J b (base (scale h))‖^2 ≤
      2 * ((6*τ)^2 + (7*τ+1/16)^2) * ‖base (scale h)‖^2 := by
  rw [pair_norm (base (scale h))]
  exact pair_error (a.P₁_error h.1) (b.P₁_error h.2) (a.Q₁_error h.1) (b.Q₁_error h.2)

theorem transfer (hτ : τ ≤ 1/128) : Nonempty (Weights.Extension (a.J b) (a.S b)) := by
  have hn := a.nonneg
  exact Weights.transfer (a.J b) (a.S b) (a.J_bijective b) (a.J_lower b) (a.J_upper b)
    (fun h => quarter (by positivity) (by positivity) (by linarith) (by linarith) (a.base_error_sq b h))
    (fun h => quarter (by positivity) (by positivity) (by linarith) (by linarith) (a.radius_error_sq b h))

end Model
end Curvature.FIO.Coercivity
