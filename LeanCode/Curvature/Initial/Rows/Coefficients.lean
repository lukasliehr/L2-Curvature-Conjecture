import Curvature.Initial.Rows.Contractions
import Curvature.Initial.Rows.Divergence

/-!
# The scalar coefficients of the two adjoints

In `st:fd084-1:symbol-rows` differentiate J by substituting the
scaled identities first. The scalar derivative of S then contains
only the divided form T and the second acceleration. The second
adjoint coefficient K only needs a first-order expansion.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

namespace LinearOrderTerm

theorem ns :
    LinearOrderTerm (fun a x => fderiv ℝ a.D.s x (a.D.first.N x) / a.d) := by
  refine ((((alpha_dot left (Moving.direction left)).add
    ((alpha_dot right (Moving.direction right)).scale .s)).add
    ((eval right false (Moving.direction right) (Moving.direction right)).scale .d))).congr
      fun p => ?_
  exact (p.D.Ns p.pos p.mem).symm

theorem div :
    LinearOrderTerm (fun a x => a.M.div (a.D.U₁ a.d) x) :=
  ((trace_T.add ((trace left false).scale (ConstantOrder.d.mul .S))).sub ns).congr
    fun p => (p.D.div_U₁ p.pos p.mem).symm

theorem S_first :
    LinearOrderTerm (fun a x => fderiv ℝ (a.D.S a.d) x (a.D.U₁ a.d x)) := by
  refine (((eval_T (Moving.direction left) Moving.R).scale (.const (-1))).sub
    ((alpha_dot right Moving.R).scale .H)).congr fun p => ?_
  simp only [atPoint,Input.direction,p.D.deriv_S p.pos p.mem,p.D.nabla_R_U₁ p.pos p.mem]
  rw [p.M.symmetric p.mem.1 (p.D.R p.d p.x),map_sub,sub_apply,map_neg,neg_apply,map_smul,smul_apply,
    smul_eq_mul,p.M.musical p.mem.1,neg_one_mul]
  rfl

theorem s_first :
    LinearOrderTerm (fun a x => fderiv ℝ a.D.s x (a.D.U₁ a.d x)) := by
  refine ((S_first.scale (ConstantOrder.d.mul .d)).scale (.const (-1))).congr fun p => ?_
  simp only [atPoint,p.D.deriv_s p.pos p.mem,neg_one_mul,sq]

theorem H_first :
    LinearOrderTerm (fun a x => fderiv ℝ (a.D.H a.d) x (a.D.U₁ a.d x)) :=
  ((S_first.scale ((ConstantOrder.const 1).add .s)).add (s_first.scale .S)).congr
    fun p => (p.D.deriv_H p.pos p.mem _).symm

theorem J : LinearOrderTerm Input.J :=
  (div.add (log_first right)).sub (H_first.scale .invH)

end LinearOrderTerm

theorem log_first_order (s t : Side) :
    Geo (fun p => fderiv ℝ (p.phase t).logA p.x (p.direction s p.x)) :=
  (scalar_first s t geo).congr fun p => (p.phase t).logA_fderiv p.mem.1 _

theorem K_first_order : Geo (atPoint Input.K) :=
  ((((Geo.divergence right).add (log_first_order right left)).add
    (log_first_order right right)).sub ((Geo.deriv_H right).left
      ((Coeff.const 2).mul (.var .invH))))

end Curvature.Initial.Rows
