import Curvature.Initial.Rows.Coefficients

/-!
# One list of rows for the double divergence

Lemma `st:fd084-1:symbol-rows`. The expression for G has grade (1,1).
Each derivative of a factor keeps its grade. Thus the product with K
and the differentiated expression have the same two counts, including
at zero values of either symbol.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

theorem G_term : Term (1,1) Input.G := by
  have hj := (LinearOrderTerm.J.complex.times left).times right
  have hb := (Term.scalar left sym).times right
  have hc := (Term.scalar right sym).times left
  change Term (1,1) _ at hj hb hc
  refine (hj.add (hb.add hc)).congr fun p => ?_
  have h₁ : DifferentiableAt ℝ (p.symbol left) p.x :=
    (scalar_regular left sym p).differentiableAt (by norm_num)
  have h₂ : DifferentiableAt ℝ (p.symbol right) p.x :=
    (scalar_regular right sym p).differentiableAt (by norm_num)
  simp only [atPoint,Input.G,Input.amplitude,along,Input.scalar,Input.direction,
    fderiv_mul h₁ h₂,add_apply,smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

theorem combination :
    Second (1,1) (fun p => ((p.D.H p.d p.x)⁻¹ : ℝ)^2 *
      (fderiv ℝ p.G p.x (p.D.U₂ p.d p.x) + (p.K p.x : ℂ) * p.G p.x)) :=
  (G_term.change.add (two K_first_order.first G_term.value)).left
    (by simp only [sq]; exact (Polynomial.gen .invH).mul (.gen .invH))

theorem symbol_rows :
    ∃ rs : List Row, ∀ p : Point, p.divergence p.x = (rs.map fun r => r.value p).sum := by
  obtain ⟨rs,hr⟩ := rows combination
  refine ⟨rs,fun p => ?_⟩
  rw [p.divergence_eq p.mem,mul_assoc,hr p]

theorem cap_rows : ∃ rs : List Row,
    ∀ (P : StructuredSymbol.Pair) {w z : Angular.Sphere}
      (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap)
      {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) (x : Ambient),
      let a := P.G.pair w z l₁ l₂ h₁ h₂
      a.adjoint₂ (a.adjoint₁ (fun y => P.b.value (y,w) * star (P.c.value (y,z)))) x =
        (rs.map fun r => r.value (atCaps P hw hz h₁ h₂ x)).sum := by
  obtain ⟨rs,h⟩ := symbol_rows
  exact ⟨rs, fun P _ _ hw hz _ _ h₁ h₂ x => h (atCaps P hw hz h₁ h₂ x)⟩

end Curvature.Initial.Rows
