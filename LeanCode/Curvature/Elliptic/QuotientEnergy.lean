import Curvature.Elliptic.QuotientEnergy.Estimate

/-!
# Differentiated elliptic energy identities

Lemma 7.17 (`st:fd007-1:quotient-energy`). This module separates the
regularity step from the sharp estimate. The estimate uses only the
existence of square-integrable weak derivatives of the gradient and
does not depend on the constants in a preliminary regularity bound.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace Curvature.Elliptic.QuotientEnergy

open Sobolev DifferenceQuotient

variable {q : Field Mat} {a b M : ℝ} {u : DotH1 ℝ ℝ} {r : L2Field ℝ} {F : H1 ℝ Point}

/-- The k-th row of a vector field's weak derivative array. -/
def rowD (F : H1 ℝ Point) (k : Index) : Field Point := fun x => F.gradient x k

theorem row_mem (F : H1 ℝ Point) (k : Index) : MemLp (rowD F k) 2 volume :=
  (Lp.memLp F.gradient).eval_piLp k

/-- The order on the Hessian is exterior direction followed by
the component of the original gradient. -/
structure Conclusion (q : Field Mat) (a M : ℝ) (u : DotH1 ℝ ℝ) (r : L2Field ℝ)
    (F H : H1 ℝ Point) : Prop where
  gradient : H.value = u.gradient
  commute : ∀ k, WeakGradient ⊤ (fun x => u.gradient x k) (rowD H k)
  estimate : ∀ k, n₂ (rowD H k) ≤ a⁻¹ * (‖r‖ + n₂ (rowD F k) + M * ‖u.gradient‖)
  identity : ∀ k (v : DotH1 ℝ ℝ),
    (∫ x, ⟪act q (rowD H k) x, v.gradient x⟫) = -(∫ x, r x * (v.gradient x) k) -
      ∫ x, ⟪rowD F k x + act (coord k q) u.gradient x, v.gradient x⟫

theorem conclusion_of_gradient (h : Ellipticity q a b M)
    (he : Equation q u.gradient r F.value)
    {H : H1 ℝ Point} (hh : H.value = u.gradient) : Conclusion q a M u r F H := by
  have hd (k : Index) : Partial ⊤ k u.gradient (rowD H k) := by
    rw [← hh]
    exact H.weak.2 k
  refine ⟨hh, fun k => mixed_gradient u.weak (hd k), fun k => ?_, fun k v => ?_⟩
  · have hb := differentiated_estimate h u.weak (Lp.memLp _) (Lp.memLp _) he
      (row_mem H k) (row_mem F k) (hd k) (F.weak.2 k)
    rw [Lp.norm_def r, Lp.norm_def u.gradient]
    exact hb
  · exact differentiated_energy h (Lp.memLp _) (Lp.memLp _) he
      (row_mem H k) (row_mem F k) (hd k) (F.weak.2 k) v

/-- Reduction to global square integrability of an ordered weak Hessian. -/
theorem conclusion_of_hessian (h : Ellipticity q a b M)
    (he : Equation q u.gradient r F.value)
    {D : Field (Hessian ℝ)} (hm : MemLp D 2 volume) (hd : WeakHessian ⊤ u.value D) :
    ∃ H : H1 ℝ Point, Conclusion q a M u r F H := by
  have hh := (weak_hessian_eq u.weak
    (((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    ((hm.locallyIntegrable (by norm_num)).locallyIntegrableOn _)).mp hd
  let H := H1.ofWeak ℝ (Lp.memLp u.gradient) hm hh
  exact ⟨H, conclusion_of_gradient h he (Lp.ext (H1.ofWeak_ae ℝ (Lp.memLp u.gradient) hm hh).1)⟩

end Curvature.Elliptic.QuotientEnergy
