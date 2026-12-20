import Curvature.Elliptic.WindowEnergy.Forms

/-!
# The coercive energy isomorphism

For `st:fd007-1:window-energy`, convert a measurable representative
to its operator-valued L∞ class. The lower bound is used under the
integral, so the exceptional set may contain arbitrary matrix values.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.WindowEnergy
open Sobolev QuotientEnergy

variable {q : Field Mat} {a b : ℝ}

structure Bounds (q : Field Mat) (a b : ℝ) : Prop where
  measurable : AEStronglyMeasurable q volume
  positive : 0 < a
  order : a ≤ b
  symmetric : ∀ᵐ x ∂volume, (q x).IsSymm
  lower : ∀ᵐ x ∂volume, ∀ v : Point, a * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (q x) v,v⟫
  upper : ∀ᵐ x ∂volume, ‖euclideanOperator (q x)‖ ≤ b

theorem Bounds.mem (h : Bounds q a b) :
    MemLp (fun x => euclideanOperator (q x)) ⊤ volume :=
  memLp_top_of_bound ((DifferenceQuotient.matrixAction 3).continuous.comp_aestronglyMeasurable
    h.measurable) b h.upper

def Bounds.coefficient (h : Bounds q a b) : Coeff := h.mem.toLp _

theorem Bounds.coefficient_ae (h : Bounds q a b) :
    ⇑h.coefficient =ᵐ[volume] (fun x => euclideanOperator (q x)) := h.mem.coeFn_toLp

theorem Bounds.norm_coefficient_le (h : Bounds q a b) : ‖h.coefficient‖ ≤ b := by
  rw [coefficient, Lp.norm_toLp, eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal (h.positive.le.trans h.order)
    (eLpNormEssSup_le_of_ae_bound h.upper)

theorem Bounds.action_ae (h : Bounds q a b) (U : L2Field Point) :
    ⇑(action h.coefficient U) =ᵐ[volume] act q U := by
  apply (WindowEnergy.action_ae _ _).trans
  filter_upwards [h.coefficient_ae] with x hx
  rw [hx,act]

theorem Bounds.integrable (h : Bounds q a b) (u v : Energy) :
    Integrable (fun x => ⟪act q u.gradient x,v.gradient x⟫) volume :=
  pair_integrable ((Lp.memLp _).ae_eq (h.action_ae u.gradient)) (Lp.memLp _)

theorem Bounds.operator_apply (h : Bounds q a b) (u v : Energy) :
    operator h.coefficient u v = ∫ x, ⟪act q u.gradient x,v.gradient x⟫ := by
  rw [WindowEnergy.operator_apply]
  apply integral_congr_ae
  filter_upwards [h.coefficient_ae] with x hx
  rw [hx,act]

theorem Bounds.coercive (h : Bounds q a b) (u : Energy) :
    a * ‖u‖ ^ 2 ≤ operator h.coefficient u u := by
  have he : ‖u‖ ^ 2 = ∫ x, ⟪u.gradient x,u.gradient x⟫ := by
    rw [← L2.inner_def,real_inner_self_eq_norm_sq,u.norm_gradient]
  rw [he, ← integral_const_mul, h.operator_apply]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) u.gradient u.gradient).const_mul a)
    (h.integrable u u) ?_
  filter_upwards [h.lower] with x hx
  rw [real_inner_self_eq_norm_sq]
  exact hx _

/-- View the iterated continuous map as a bilinear form for the
coercive isomorphism theorem. -/
private def bilinear (S : Energy →L[ℝ] Dual) : Energy →ₗ[ℝ] Energy →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => S u v)
    (fun u w v => by rw [map_add,add_apply])
    (fun c u v => by rw [map_smul,smul_apply])
    (fun u v w => map_add (S u) v w) (fun c u v => map_smul (S u) c v)

theorem Bounds.isomorphism (h : Bounds q a b) :
    ∃ S : Energy ≃L[ℝ] Dual, S.toContinuousLinearMap = operator h.coefficient ∧
      ‖S.symm.toContinuousLinearMap‖ ≤ a⁻¹ := by
  have hb (u v : Energy) : |operator h.coefficient u v| ≤ b * ‖u‖ * ‖v‖ :=
    (operator_bound _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.norm_coefficient_le (norm_nonneg _)) (norm_nonneg _))
  obtain ⟨S,hs,hi⟩ := coercive_isomorphism (bilinear (operator h.coefficient)) hb h.positive h.coercive
  exact ⟨S, ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext (hs u), by rwa [one_div] at hi⟩

end Curvature.Elliptic.WindowEnergy
