import Curvature.Initial.Structure.Hessian.Projected

/-!
# Tangential derivative of the normal acceleration

For Lemma 49.9(c) (`st:initial-angular:structure`), differentiate
the identity relating the projected lapse gradient to the acceleration
on the open regular set. This leaves only a single division by the
positive lapse after the product rule.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {f : M → ℝ}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem lapse_gradient_eq (hp : p ∈ U) :
    dP g u (lapse g u) p = (-lapse g u p) • D.alpha p := by
  rw [D.alpha_eq hp,smul_smul,neg_mul_neg,mul_inv_cancel₀ (D.lapse_pos hp).ne',one_smul]

theorem lapse_gradient_derivative (hp : p ∈ U) (v : TangentSpace I p) :
    D.metric.vectorDerivative (dP g u (lapse g u)) p v =
      (-(mvfderiv I (lapse g u) p v)) • D.alpha p +
        (-lapse g u p) • D.metric.vectorDerivative D.alpha p v := by
  obtain ⟨X,_,rfl⟩ := prescribed p v
  have ha := (D.smooth_alpha.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have hl := (D.smooth_lapse.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have he : ∀ᶠ q in 𝓝 p, dP g u (lapse g u) q = ((-lapse g u) • D.alpha) q :=
    (D.open_set.eventually_mem hp).mono fun _ hq => D.lapse_gradient_eq hq
  have H := D.metric.toSmoothMetric.cov_congr (X := X) (p := p) rfl he
  rw [D.metric.toSmoothMetric.cov_leibniz X ha hl.neg,act,mvfderiv_neg,neg_apply,Pi.neg_apply] at H
  exact H

private theorem solve_acceleration {a : ℝ} (ha : 0 < a) (l A B : ℝ) :
    B = -a⁻¹ * l * A - a⁻¹ * ((-l) * A + (-a) * B) := by
  field_simp
  ring

theorem alpha_derivative (s : ℝ) (x : level U u s) :
    letI := (D.embedded s).charted
    ∀ v w : TangentSpace J x,
    g x.val (D.metric.vectorDerivative D.alpha x.val (D.incl s x v)) (D.incl s x w) =
      g x.val (D.alpha x.val) (D.incl s x v) * g x.val (D.alpha x.val) (D.incl s x w) -
        (lapse g u x.val)⁻¹ *
          Tensor.evaluate Fin.elim0 ![v,w] (D.leafHessian s (lapse g u) x) := by
  letI := (D.embedded s).charted
  intro v w
  rw [← D.leaf_hessian_projected s D.smooth_lapse x v w,
    D.lapse_gradient_derivative x.property.1,map_add,map_smul,map_smul,
    add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    D.alpha_pair x.property.1 (D.incl s x v),D.proj_incl]
  exact solve_acceleration (D.lapse_pos x.property.1) _ _ _

end Curvature.Initial.LocalLevels.Data
