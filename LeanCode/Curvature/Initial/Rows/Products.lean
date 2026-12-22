import Curvature.Initial.Rows.Span

/-!
# Products in the admissible row classes

Lemma `st:fd084-1:symbol-rows`. Multiplying first fields on
different sides keeps exactly one factor of the separation for
each normal component. On the same side both factors can be
absorbed in a direction polynomial.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

variable {s : Side} {t u : Grade} {f g : Value}

theorem raw (s : Side) (a : Low) : Raw s (grade s a.kind) (a.eval s) :=
  Span.atom a

theorem first (s : Side) (a : Low) : First (grade s a.kind) (a.scaled s) :=
  Span.atom (s,a)

theorem second (s : Side) (a : High) : Second (grade s a.kind) (a.eval s) :=
  Span.atom (Piece.second s a)

theorem same (hf : Raw s t f) (hg : Raw s u g) : Second (t+u) (fun p => f p * g p) :=
  hf.product hg fun a b => Span.atom (Piece.same s a b)

theorem two (hf : First t f) (hg : First u g) : Second (t+u) (fun p => f p * g p) := by
  refine hf.product hg ?_
  rintro ⟨i,a⟩ ⟨j,b⟩
  change Second (grade i a.kind + grade j b.kind) (fun p => a.scaled i p * b.scaled j p)
  by_cases h : i = j
  · subst j
    exact ((same (raw i a) (raw i b)).left
      (a.factor_polynomial.mul b.factor_polynomial)).congr fun p => by simp only [Low.scaled]; ring
  cases i <;> cases j
  · exact (h rfl).elim
  · exact Span.atom (Piece.cross a b)
  · rw [add_comm]
    exact (Span.atom (w := Piece.count) (e := Piece.eval) (Piece.cross b a)).congr
      fun _ => mul_comm _ _
  · exact (h rfl).elim

theorem alpha (s : Side) (i : I) : First 0 (fun p => ((p.phase s).alpha p.x i : ℂ)) :=
  (first s (.alpha i)).congr fun _ => one_mul _

theorem theta (s : Side) (b : Bool) (i j : I) :
    First 0 (fun p => (p.form s b p.x (axis i) (axis j) : ℂ)) :=
  (first s (.form b i j)).congr fun _ => one_mul _

theorem tangent (s : Side) (i : I) :
    First (unitGrade s) (fun p => fderiv ℝ (p.symbol s) p.x ((p.phase s).project p.x (axis i))) :=
  (first s (.tangent i)).congr fun _ => one_mul _

theorem normal (s : Side) (k : Kind) :
    First (grade s k) (fun p => (p.d : ℂ) * fderiv ℝ (p.scalar s k) p.x ((p.phase s).N p.x)) :=
  first s (.normal k)

end Curvature.Initial.Rows
