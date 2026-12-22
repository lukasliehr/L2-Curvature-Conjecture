import Curvature.Initial.RowFields.Basic

/-!
# Relating single-angle fields to the differentiated rows

Only the two normal rows use the extra separation factor. A frozen
normal contributes zero to the bulk part of an opposite-side product.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowFields
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

def angle (w z : Sphere) : Side → Sphere
  | left => w
  | right => z

variable (P : Pair) {w z : Sphere} (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap)
    {l₁ l₂ : ℝ} (h₁ : 0 < l₁) (h₂ : 0 < l₂) (x : Ambient)

local notation "p" => Rows.atCaps P hw hz h₁ h₂ x

theorem symbol_eval (s : Side) : Rows.symbol s p = symbol P s (angle w z s) x := by
  cases s <;> rfl

theorem low_eval (s : Side) (a : Low) :
    a.eval s p = low P s a (angle w z s) x := by
  cases a with
  | form b i j => cases s <;> cases b <;> rfl
  | normal k => cases s <;> cases k <;> rfl
  | _ => cases s <;> rfl

theorem form_eval (s : Side) (b : Bool) :
    (Rows.onCaps P w z h₁ h₂).form s b = form P s b (angle w z s) := by
  funext y
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro u
  cases s <;> cases b <;> rfl

theorem high_eval (s : Side) (a : High) :
    a.eval s p = high P s a (angle w z s) x := by
  cases a with
  | form b i j k =>
    exact congrArg (fun t => (Chart.formD P.G.metric.dot t x (axis i) (axis j) (axis k) : ℂ))
      (form_eval P h₁ h₂ s b)
  | hessian k i j => cases s <;> cases k <;> rfl

theorem factor_eval (a : Low) : a.factor p = (factor P a : ℂ) := by
  cases a <;> simp [Rows.Low.factor,factor,isNormal]
  rfl

theorem scaled_eval (s : Side) (a : Low) :
    a.scaled s p = (factor P a : ℂ) * low P s a (angle w z s) x := by
  rw [Rows.Low.scaled,low_eval,factor_eval]

def scaled (s : Side) (a : Low) (w : Sphere) (x : Ambient) :=
  (factor P a : ℂ) * low P s a w x

def increment (a : Low) (w : Sphere) := scaled P left a w - frozen P a

theorem increment_eq (a : Low) (ha : isNormal a = false) (w : Sphere) :
    increment P a w = low P left a w - low P left a P.pair.left.center := by
  ext x
  simp [increment,frozen,scaled,factor,ha]

theorem increment_normal (k : Kind) (w : Sphere) :
    increment P (.normal k) w = scaled P left (.normal k) w := by
  simp [increment,frozen,isNormal]

theorem cross_eval (a b : Low) :
    (Rows.Piece.cross a b).eval p = frozen P a x * scaled P right b z x +
      increment P a w x * scaled P right b z x := by
  change a.scaled left p * b.scaled right p = _
  rw [scaled_eval,scaled_eval]
  change scaled P left a w x * scaled P right b z x = _
  rw [increment,Pi.sub_apply,sub_mul]; ring

end Curvature.Initial.RowFields
