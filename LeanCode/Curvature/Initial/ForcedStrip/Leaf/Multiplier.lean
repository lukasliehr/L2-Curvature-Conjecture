import Curvature.Initial.ForcedStrip.Leaf.Estimates.Complex
import Curvature.Initial.ForcedStrip.Leaf.Contraction

/-!
# Multiplication by a fixed tensor coefficient

Item (P3)(iv) of `st:initial-angular:setting`. The chosen pairing
uses every input position exactly once. An input may be paired to
an output position for a free slot, or to another input position
for a contraction. Dualizing the output slots gives a uniform
description of index changes and free-slot permutations.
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

namespace Layout

abbrev Positions (r t : ℕ) := Fin r ⊕ Fin t

def read {r t : ℕ} (i : Slot r t) : Positions r t → Fin 3 := Sum.elim i.1 i.2

def vector {r t : ℕ} : Positions r t → Bool := Sum.elim (fun _ => true) (fun _ => false)

abbrev Inputs (r t u v : ℕ) := Positions r t ⊕ Positions u v

/-- Write a bilinear contraction as a pairing with the dual of the
output. A pair of two output positions would insert an extra metric. -/
structure Plan (r t u v a b : ℕ) where
  n : ℕ
  paired : (Fin n ⊕ Fin n) ≃ (Inputs r t u v ⊕ Positions a b)
  source : ∀ i, ∃ p, paired (.inl i) = .inl p

def link (G : Mat 3) (upper left : Bool) (i j : Fin 3) : ℝ :=
  if upper then (if left then G i j else if i = j then 1 else 0)
  else if left then (if i = j then 1 else 0) else G⁻¹ i j

variable {r t u v a b : ℕ}

def variance : Inputs r t u v ⊕ Positions a b → Bool :=
  Sum.elim (Sum.elim vector vector) (fun i => !(vector i))

def indices (i : Slot r t) (j : Slot u v) (k : Slot a b) :
    Inputs r t u v ⊕ Positions a b → Fin 3 :=
  Sum.elim (Sum.elim (read i) (read j)) (read k)

def Plan.weight (D : Plan r t u v a b) (G : Mat 3)
    (i : Slot r t) (j : Slot u v) (k : Slot a b) : ℝ :=
  ∏ l, link G (variance (D.paired (.inl l))) (variance (D.paired (.inr l)))
    (indices i j k (D.paired (.inl l))) (indices i j k (D.paired (.inr l)))

def Plan.matrix (D : Plan r t u v a b) (G : Mat 3) (m : Slot r t → ℂ)
    (k : Slot a b) (j : Slot u v) : ℂ :=
  ∑ i, (D.weight G i j k : ℂ) * m i

def Plan.product (D : Plan r t u v a b) (G : Mat 3) (m : Slot r t → ℂ)
    (z : Slot u v → ℂ) (k : Slot a b) : ℂ :=
  ∑ j, D.matrix G m k j * z j

def Plan.row (D : Plan r t u v a b) (g : Field) (F : Phase) (w : Sphere)
    (s : ℝ) (m : ComplexField r t) (k : Slot a b) (j : Slot u v) (y : Plane) :=
  D.matrix (g (F.X w (s,y))) (fun i => m i (F.X w (s,y))) k j

end Layout

open Layout (Plan)

variable {r t u v a b : ℕ}

def coefficient (g : Field) (F : Phase) (w : Sphere) (s : ℝ) (m : ComplexField r t) :=
  lpRow F g w s ⊤ m + Norms.leafLp F g w s 2 (fun x =>
    combined (F.tensorPLength g w (part Complex.re m) x)
      (F.tensorPLength g w (part Complex.im m) x))

structure MultiplierMap (CL : ℝ) (g : Field) (F : Phase) (w : Sphere)
    (s ρ : ℝ) (m : ComplexField r t) (D : Plan r t u v a b) where
  op : Row (Slot u v) ρ →L[ℂ] Row (Slot a b) ρ
  estimate : ∀ Z, rowSize (op Z) ≤ ENNReal.ofReal CL * coefficient g F w s m * rowSize Z
  distribution : ∀ Z k, Acts (D.row g F w s m k) Z (op Z k)
  smooth : ∀ {z : Slot u v → Plane → ℂ} {Z}, Charts z Z → ∀ k,
    Norms.Represents (fun y => D.product (g (F.X w (s,y))) (fun i => m i (F.X w (s,y)))
      (fun j => z j y) k) (op Z k)

/-- All three slot types are selected from the fixed finite list.
A single operator is supplied for all Sobolev inputs once the
coefficient, the exponent and the pairing have been specified. -/
def Multiplier (T : Types) (CL : ℝ) (g : Field) (F : Phase) : Prop :=
  ∀ w : Sphere, ∀ s ∈ times 2, ∀ {r t u v a b : ℕ},
    (r,t) ∈ T.members → (u,v) ∈ T.members → (a,b) ∈ T.members →
    ∀ D : Plan r t u v a b, ∀ ρ : ℝ, |ρ| ≤ 1/2 →
    ∀ m : ComplexField r t, SmoothRow F w s m →
      coefficient g F w s m < ⊤ → Nonempty (MultiplierMap CL g F w s ρ m D)

theorem MultiplierMap.unique {CL s ρ : ℝ} {g : Field} {F : Phase} {w : Sphere}
    {m : ComplexField r t} {D : Plan r t u v a b}
    (A B : MultiplierMap CL g F w s ρ m D) : A.op = B.op :=
  ContinuousLinearMap.ext fun Z => funext fun k =>
    (A.distribution Z k).unique (B.distribution Z k)

theorem MultiplierMap.smooth_estimate {CL s ρ : ℝ} {g : Field} {F : Phase} {w : Sphere}
    {m : ComplexField r t} {D : Plan r t u v a b}
    (A : MultiplierMap CL g F w s ρ m D) {z : Slot u v → Plane → ℂ} {Z : Row (Slot u v) ρ} (hz : Charts z Z) :
    (∑ k, Norms.size ρ (fun y => D.product (g (F.X w (s,y))) (fun i => m i (F.X w (s,y)))
      (fun j => z j y) k)) ≤ ENNReal.ofReal CL * coefficient g F w s m *
        ∑ j, Norms.size ρ (z j) := by
  simp_rw [fun k => (A.smooth hz k).size_eq,fun j => (hz.2 j).size_eq]
  exact A.estimate Z

end Curvature.Initial.ForcedStrip.Leaf
