import Curvature.Initial.Rows.Directions

/-!
# Cartesian components and symbol multiplicity

Definition `st:fd084-1:rows`. Count the two symbols separately.
The projected differential is taken as a covector, so the inverse
metric is used when pairing two covectors. A normal field on each
of two different sides carries its own factor of d.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

abbrev Grade := ℕ × ℕ

def unitGrade : Side → Grade
  | left => (1,0)
  | right => (0,1)

def grade (s : Side) : Kind → Grade
  | geo => 0
  | sym => unitGrade s

def symbol (s : Side) : Value := fun p => p.symbol s p.x

def powers (b : Grade) : Value := fun p => symbol left p ^ b.1 * symbol right p ^ b.2

inductive Low
  | form (divided : Bool) (i j : I)
  | alpha (i : I)
  | tangent (i : I)
  | normal (k : Kind)
  deriving DecidableEq, Fintype

inductive High
  | form (divided : Bool) (i j k : I)
  | hessian (kind : Kind) (i j : I)
  deriving DecidableEq, Fintype

def Low.kind : Low → Kind
  | .tangent _ => sym
  | .normal k => k
  | _ => geo

def High.kind : High → Kind
  | .form .. => geo
  | .hessian k _ _ => k

def Low.eval (s : Side) : Low → Value
  | .form b i j => fun p => p.form s b p.x (axis i) (axis j)
  | .alpha i => fun p => (p.phase s).alpha p.x i
  | .tangent i => fun p => fderiv ℝ (p.symbol s) p.x ((p.phase s).project p.x (axis i))
  | .normal k => fun p => fderiv ℝ (p.scalar s k) p.x ((p.phase s).N p.x)

def Low.factor : Low → Value
  | .normal _ => fun p => p.d
  | _ => fun _ => 1

def Low.scaled (s : Side) (a : Low) : Value := fun p => a.factor p * a.eval s p

theorem Low.factor_polynomial (a : Low) : Polynomial a.factor := by
  cases a
  · exact .const 1
  · exact .const 1
  · exact .const 1
  · exact .gen .d

def High.eval (s : Side) : High → Value
  | .form b i j k => fun p =>
      Chart.formD p.M.dot (p.form s b) p.x (axis i) (axis j) (axis k)
  | .hessian a i j => fun p =>
      p.M.complexHessian (p.scalar s a) p.x (axis i) ((p.phase s).project p.x (axis j))

/-- The three allowed forms of the differentiated factor. -/
inductive Piece
  | second (s : Side) (a : High)
  | same (s : Side) (a b : Low)
  | cross (a b : Low)
  deriving DecidableEq, Fintype

def Piece.count : Piece → Grade
  | .second s a => grade s a.kind
  | .same s a b => grade s a.kind + grade s b.kind
  | .cross a b => grade left a.kind + grade right b.kind

def Piece.eval : Piece → Value
  | .second s a => a.eval s
  | .same s a b => fun p => a.eval s p * b.eval s p
  | .cross a b => fun p => a.scaled left p * b.scaled right p

/-- An admissible row, with its polynomial fixed over all inputs. -/
structure Row where
  q : Value
  polynomial : Polynomial q
  b : Grade
  piece : Piece
  occurrences : b + piece.count = (1,1)

namespace Row

theorem exponents (r : Row) : r.b.1 ≤ 1 ∧ r.b.2 ≤ 1 := by
  have h₁ := congrArg Prod.fst r.occurrences
  have h₂ := congrArg Prod.snd r.occurrences
  simp only [Prod.fst_add,Prod.snd_add] at h₁ h₂
  omega

def value (r : Row) (p : Point) :=
  p.prefactor p.x * (r.q p * powers r.b p * r.piece.eval p)

end Row

end Curvature.Initial.Rows
