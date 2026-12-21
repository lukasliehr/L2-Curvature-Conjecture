import Curvature.Calculus.ProductDerivative
import Curvature.Harmonic.Exterior.Basic

/-!
# Common bounds for one exterior induction step

For `st:a3-harmonic-order:coordinates` use a scalar bound for each
ordered derivative of a component of the pair (DG,J). One finite
list of products controls the error terms of all the equations.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Calculus.ProductDerivative (Component Factor Field Word ordered)

def Control (G J : Field) (n : ℕ) (r D : ℝ) : Prop :=
  ∀ c : Component, ∀ I : Word, I.length ≤ n →
    eLpNorm (ordered I (c.value G J)) 2 (Weighted.vol (Weighted.exterior r)) ≤ ENNReal.ofReal D

def product (G J : Field) (l : List Factor) (x : X) :=
  (l.map (fun a => a.value G J x)).prod

def errors (G J : Field) (L : List (List Factor)) (D : ℝ) (v : X → ℝ) (x : X) :=
  |v x| + D * (L.map (fun l => |product G J l x|)).sum

structure Equations (G J : Field) (n : ℕ) (r D : ℝ) (L : List (List Factor))
    (v : X → ℝ) : Prop where
  metric : ∀ i j k, ∀ I : Word, I.length + 2 = n → ∀ x ∈ Weighted.exterior r,
    |∑ a, ∑ b, (G x)⁻¹ a b * ordered (a::b::I) ((Component.metric i j k).value G J) x| ≤
      errors G J L D v x
  second : ∀ j k, ∀ I : Word, I.length = n → ∀ x ∈ Weighted.exterior r,
    |ordered I ((Component.second j k).value G J) x| ≤ errors G J L D v x

end Curvature.Harmonic.ExteriorChart
