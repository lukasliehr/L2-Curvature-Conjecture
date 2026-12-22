import Curvature.Initial.Rows.Divergence.Basic

/-!
# Logarithmic derivative of the real coefficient

Each real adjoint field equals a scaled direction multiplied by
a lapse and the reciprocal of dH. Differentiating the product with
H gives the coefficient derivative on the positive-angle set.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows.Input
open Parabolic.Graph (Ambient)
open Double (multiple)
open Side (left right)

variable (a : Input) {x : Ambient}

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


theorem J_regular : ContDiffOn ℝ 1 a.J a.D.U := by
  have hn : (1:ℕ∞ω) + 1 ≤ 2 := by norm_num
  have hU := (a.D.U₁_regular a.d).mono a.D.U_subset
  have hU' := hU.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  have hl : ContDiffOn ℝ 2 a.D.second.logA a.D.U :=
    (a.D.second.a_regular.mono a.D.U_subset).log (fun _ hx => (a.D.second.a_pos hx.1).ne')
  have hH := (a.D.H_regular a.d).mono a.D.U_subset
  exact ((a.M.div_regular a.D.open_U a.D.U_subset hn hU).add
    ((hl.fderiv_of_isOpen a.D.open_U hn).clm_apply hU')).sub
    (((a.D.H_inv_regular a.pos).of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).mul
      ((hH.fderiv_of_isOpen a.D.open_U hn).clm_apply hU'))

theorem J_diff (hx : x ∈ a.D.U) : DifferentiableAt ℝ a.J x :=
  (a.J_regular.contDiffAt (a.D.open_U.mem_nhds hx)).differentiableAt one_ne_zero

theorem G_regular : ContDiffOn ℝ 1 a.G a.D.U := by
  have h := a.amplitude_regular.mono a.D.U_subset
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn a.J_regular).mul
    (h.of_le (by norm_num : (1:ℕ∞ω) ≤ 2))).add
    ((h.fderiv_of_isOpen a.D.open_U (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply
      (((a.D.U₁_regular a.d).mono a.D.U_subset).of_le (by norm_num)))

theorem G_diff (hx : x ∈ a.D.U) : DifferentiableAt ℝ a.G x :=
  (a.G_regular.contDiffAt (a.D.open_U.mem_nhds hx)).differentiableAt one_ne_zero

def factor (p : Double.Phase a.M) (x : Ambient) : ℝ := p.a x * a.d⁻¹ * (a.D.H a.d x)⁻¹

theorem factor_diff (p : Double.Phase a.M) (hx : x ∈ a.D.U) :
    DifferentiableAt ℝ (a.factor p) x := by
  have ha := (p.a_regular.contDiffAt (a.M.open_set.mem_nhds hx.1)).differentiableAt (by norm_num)
  exact (ha.mul_const _).mul (a.D.H_inv_diff a.pos hx)

theorem factor_deriv (p : Double.Phase a.M) (hx : x ∈ a.D.U) (v : Ambient) :
    fderiv ℝ (a.factor p) x v = a.factor p x *
      (fderiv ℝ p.logA x v - (a.D.H a.d x)⁻¹ * fderiv ℝ (a.D.H a.d) x v) := by
  have ha := (p.a_regular.contDiffAt (a.M.open_set.mem_nhds hx.1)).differentiableAt (by norm_num)
  have he : (fun y => a.D.H a.d y * a.factor p y) =ᶠ[𝓝 x] fun y => p.a y * a.d⁻¹ := by
    filter_upwards [a.D.open_U.mem_nhds hx] with y hy
    rw [factor,mul_comm,mul_assoc,inv_mul_cancel₀ (a.D.H_pos a.pos hy).ne',mul_one]
  have hh := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_fun_mul (a.D.H_diff a.d hx) (a.factor_diff p hx),fderiv_mul_const ha,
    add_apply,smul_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh
  have hp := p.a_pos hx.1
  have hH := a.D.H_pos a.pos hx
  rw [p.logA_derivative hx.1]
  apply mul_left_cancel₀ hH.ne'
  rw [eq_sub_of_add_eq hh,factor]
  field_simp

theorem A₁_eq : a.D.A₁ = fun y => a.factor a.D.second y • a.D.U₁ a.d y := by
  funext y
  rw [Double.Data.A₁,factor,Double.Data.U₁,smul_smul,Double.Data.H,inv_div]
  congr 1
  have hd := a.pos
  rw [div_eq_mul_inv,div_eq_mul_inv]
  field_simp

theorem A₂_eq : a.D.A₂ = fun y => a.factor a.D.first y • a.D.U₂ a.d y := by
  funext y
  rw [Double.Data.A₂,factor,Double.Data.U₂,smul_smul,Double.Data.H,inv_div]
  congr 1
  have hd := a.pos
  rw [div_eq_mul_inv,div_eq_mul_inv]
  field_simp

end Curvature.Initial.Rows.Input
