import Curvature.Initial.RowDecomposition.Basic

/-!
# Exact pointwise row identity

On parallel axes both evaluated polynomials vanish by definition.
Otherwise the lapse prefactor and all surviving powers split into
the two one-angle bulk factors, for the same underlying row.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowDecomposition
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)
open RowFields (weight factor low high scaled frozen increment side symbol)
open CapIncrements (evaluate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open RowFields (angle)

def raw (P : Pair) : Rows.Piece → Ambient → Sphere → Sphere → ℂ
  | .second s a,x,w,z => high P s a (angle w z s) x
  | .same s a b,x,w,z => low P s a (angle w z s) x * low P s b (angle w z s) x
  | .cross a b,x,w,z => scaled P left a w x * scaled P right b z x

variable (P : Pair) (x : Ambient) (w z : Sphere) (hp : 0 < P.G.h w z x)

private def point (P : Pair) {x : Ambient} {w z : Sphere} (hp : 0 < P.G.h w z x) :
    Rows.Point := ⟨Rows.onCaps P w z one_pos one_pos,x,⟨mem_univ _,hp⟩⟩

private theorem low_eq (a : Low) (s : Side) :
    a.eval s (point P hp) = low P s a (angle w z s) x := by
  cases a with
  | form b i j => cases s <;> cases b <;> rfl
  | normal k => cases s <;> cases k <;> rfl
  | _ => cases s <;> rfl

private theorem high_eq (a : High) (s : Side) :
    a.eval s (point P hp) = high P s a (angle w z s) x := by
  cases a with
  | form b i j k =>
    exact congrArg (fun t => (Chart.formD P.G.metric.dot t x (axis i) (axis j) (axis k) : ℂ))
      (RowFields.form_eval P (w := w) (z := z) one_pos one_pos s b)
  | hessian k i j => cases s <;> cases k <;> rfl

private theorem scaled_eq (a : Low) (s : Side) :
    a.scaled s (point P hp) = scaled P s a (angle w z s) x := by
  have he : a.factor (point P hp) = (factor P a : ℂ) := by
    cases a <;> simp [Rows.Low.factor,factor,RowFields.isNormal]
    rfl
  rw [Rows.Low.scaled,he,low_eq]
  rfl

private theorem raw_eq (v : Rows.Piece) :
    v.eval (point P hp) = raw P v x w z := by
  cases v with
  | second s a => exact high_eq P x w z hp a s
  | same s a b => exact congrArg₂ (· * ·) (low_eq P x w z hp a s) (low_eq P x w z hp b s)
  | cross a b =>
    exact congrArg₂ (· * ·) (scaled_eq P x w z hp a left) (scaled_eq P x w z hp b right)

theorem row_eq (R : Rows.Row) :
    row P R x w z = (P.d:ℂ)⁻¹ ^ 2 * evaluate R.q P x one_pos one_pos w z *
      bulk P left R.b.1 w x * bulk P right R.b.2 z x * raw P R.piece x w z := by
  by_cases hh : 0 < P.G.h w z x
  · have ev (q : Rows.Value) :
        evaluate q P x one_pos one_pos w z = q (point P hh) := by
      rw [evaluate,dif_pos hh]; rfl
    have pref : (point P hh).prefactor x =
        ((P.G.a w x * P.G.a z x * P.d⁻¹^2 : ℝ) : ℂ) := rfl
    have powers : Rows.powers R.b (point P hh) =
        symbol P left w x ^ R.b.1 * symbol P right z x ^ R.b.2 := rfl
    rw [row,ev,ev,Rows.Row.value,show (point P hh).x = x from rfl,pref,powers,raw_eq,
      bulk,bulk]
    push_cast
    ring
  simp [row,evaluate,hh]

end Curvature.Initial.RowDecomposition
