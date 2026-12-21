import Curvature.Initial.ForcedStrip.Leaf.Contraction.Core
import Curvature.Initial.ForcedStrip.Calculus

/-!
# Complete metric contraction in the horizontal Sobolev scale

Item (P3)(ii) of `st:initial-angular:setting`. The two types
coincide. A metric contracts each pair of vector components,
and an inverse metric contracts each pair of covector components.
Both arguments are genuine Sobolev classes, including negative
orders. With a smooth first argument the second is evaluated by
duality against the smooth metric contraction coefficient.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Leaf
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (Horizontal)
open RicciCoordinates (Mat)

variable {r t : ℕ}

def pairing (G : Mat 3) (i j : Slot r t) : ℂ := Norms.matrix r t G G⁻¹ i j

def dot (G : Mat 3) (u v : Slot r t → ℂ) :=
  ∑ j, (∑ i, pairing G i j * u i) * v j

def dotRow (g : Field) (F : Phase) (w : Sphere) (s : ℝ)
    (u : Slot r t → Plane → ℂ) (j : Slot r t) (y : Plane) :=
  ∑ i, pairing (g (F.X w (s,y))) i j * u i y

structure DotMap (CL : ℝ) (g : Field) (F : Phase) (w : Sphere) (s : ℝ) (r t : ℕ) where
  op : Row (Slot r t) (1/2) →L[ℂ] Row (Slot r t) (-1/2) →L[ℂ] Horizontal (-3/2)
  estimate : ∀ u v, ‖op u v‖ₑ ≤ ENNReal.ofReal CL * rowSize u * rowSize v
  distribution : ∀ {u : Slot r t → Plane → ℂ} {U}, Charts u U →
    ∀ V, Acts (dotRow g F w s u) V (op U V)
  smooth : ∀ {u v : Slot r t → Plane → ℂ} {U V}, Charts u U → Charts v V →
    Norms.Represents (fun y => dot (g (F.X w (s,y))) (fun i => u i y) (fun i => v i y)) (op U V)

/-- The finite list precedes the constant. Every indicated direction
and actual time uses the same constant, including the two time caps. -/
def Contraction (T : Types) (CL : ℝ) (g : Field) (F : Phase) : Prop :=
  ∀ w : Sphere, ∀ s ∈ times 2, ∀ {r t : ℕ}, (r,t) ∈ T.members →
    Nonempty (DotMap CL g F w s r t)

theorem DotMap.unique {CL s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (A B : DotMap CL g F w s r t) : A.op = B.op := by
  apply ContinuousLinearMap.ext
  have he : EqOn A.op B.op (Core (Slot r t) (1/2)) := by
    rintro U ⟨u,hu,_⟩
    exact ContinuousLinearMap.ext fun V =>
      (A.distribution hu V).unique (B.distribution hu V)
  intro U
  exact he.closure A.op.continuous B.op.continuous (dense_core _ _ U)

theorem DotMap.smooth_estimate {CL s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (A : DotMap CL g F w s r t) {u v : Slot r t → Plane → ℂ} {U : Row (Slot r t) (1/2)} {V : Row (Slot r t) (-1/2)}
    (hu : Charts u U) (hv : Charts v V) :
    Norms.size (-3/2) (fun y => dot (g (F.X w (s,y))) (fun i => u i y)
      (fun i => v i y)) ≤ ENNReal.ofReal CL *
        (∑ i, Norms.size (1/2) (u i)) * ∑ i, Norms.size (-1/2) (v i) := by
  rw [(A.smooth hu hv).size_eq]
  simp_rw [fun i => (hu.2 i).size_eq,fun i => (hv.2 i).size_eq]
  exact A.estimate U V

end Curvature.Initial.ForcedStrip.Leaf
