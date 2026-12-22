import Curvature.Initial.Rows.Basic

/-!
# Direction polynomials

Definition `st:fd084-1:rows`. The polynomial predicate applies to
functions on the entire input family. Even the coefficients chosen
before the angular variables must have a uniform spatial bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

abbrev I := Fin 3

inductive Variable
  | d | s | S | H | invH
  | normal (side : Side) (i : I)
  | R (i : I)
  | U (side : Side) (i : I)
  | metric (i j : I)
  | inverse (i j : I)
  deriving DecidableEq, Fintype

def Variable.eval : Variable → Point → ℝ
  | .d => fun p => p.d
  | .s => fun p => p.D.s p.x
  | .S => fun p => p.D.S p.d p.x
  | .H => fun p => p.D.H p.d p.x
  | .invH => fun p => (p.D.H p.d p.x)⁻¹
  | .normal t i => fun p => (p.phase t).N p.x i
  | .R i => fun p => p.D.R p.d p.x i
  | .U t i => fun p => p.direction t p.x i
  | .metric i j => fun p => p.M.g p.x i j
  | .inverse i j => fun p => (p.M.g p.x)⁻¹ i j

inductive Polynomial : Value → Prop
  | gen (v : Variable) : Polynomial (fun p => (v.eval p : ℂ))
  | coeff (f : Ambient → ℂ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
      Polynomial (fun p => f p.x)
  | add {f g} : Polynomial f → Polynomial g → Polynomial (fun p => f p + g p)
  | mul {f g} : Polynomial f → Polynomial g → Polynomial (fun p => f p * g p)

namespace Polynomial
variable {f g : Value}

theorem const (c : ℂ) : Polynomial (fun _ => c) :=
  .coeff (fun _ => c) measurable_const ⟨‖c‖,fun _ => le_rfl⟩

theorem neg (hf : Polynomial f) : Polynomial (fun p => -f p) := by
  simpa only [neg_one_mul] using (const (-1)).mul hf

theorem sub (hf : Polynomial f) (hg : Polynomial g) : Polynomial (fun p => f p - g p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem one_add_s_inv : Polynomial (fun p => ((1 + p.D.s p.x)⁻¹ : ℝ)) := by
  have he (p : Point) := p.D.inv_one_add_s p.pos p.mem
  simp_rw [he,Complex.ofReal_mul]
  exact (Polynomial.gen .S).mul (.gen .invH)

end Polynomial

end Curvature.Initial.Rows
