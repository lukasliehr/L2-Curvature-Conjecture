import Curvature.Restart.WeightedExterior.Evolution
import Curvature.Geometry.RicciCoordinates.Identity

/-!
# Principal terms and remainders for normal transport on the exterior

In `st:fd204-2:weighted-transport` the label direction is the first
index of H and K. The error expressions have no third derivatives of
the metric or lapse and no second derivatives of k. All array norms
use the full ordered tuples, including both off-diagonal entries.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def H (g : X → Mat) (p r i j : Idx) (x : X) :=
  (1/2:ℝ) * part p (part r (fun y => g y i j)) x

def K (k : X → Mat) (p i j : Idx) := part p (fun y => k y i j)

def C (g : X → Mat) (j : Idx) := gauge g j

def V (g : X → Mat) (n : X → ℝ) (p j : Idx) (x : X) :=
  (1/2:ℝ) * (n x * part p (C g j) x - part p (part j n) x)

def 𝒟 (g k : X → Mat) (p j : Idx) (x : X) :=
  ∑ i, ∑ a, (g x)⁻¹ i a * part i (K k p a j) x

def F (k : X → Mat) (n : X → ℝ) (p r i j : Idx) (x : X) :=
  -part p (part r n) x * k x i j - part p n x * K k r i j x - part r n x * K k p i j x

def lowerK (g k : X → Mat) (n : X → ℝ) (i j : Idx) (x : X) :=
  (∑ l, Γ g l i j x * part l n x) +
    n x * (Q (g x)⁻¹ (grad g x) i j - 2 * kSquare g k i j x)

def G (g k : X → Mat) (n : X → ℝ) (p i j : Idx) (x : X) :=
  part p (lowerK g k n i j) x -
    (∑ r, ∑ ℓ, part p (fun y => n y * (g y)⁻¹ r ℓ) x * H g r ℓ i j x) +
    (1/2:ℝ) * (part p n x * (part i (C g j) x + part j (C g i) x) -
      part i n x * part p (C g j) x - part j n x * part p (C g i) x)

abbrev Array2 := EuclideanSpace ℝ (Idx × Idx)
abbrev Array3 := EuclideanSpace ℝ (Idx × Idx × Idx)
abbrev Array4 := EuclideanSpace ℝ (Idx × Idx × Idx × Idx)

def Harray (g : X → Mat) (x : X) : Array4 :=
  WithLp.toLp 2 fun z => H g z.1 z.2.1 z.2.2.1 z.2.2.2 x

def Karray (k : X → Mat) (x : X) : Array3 :=
  WithLp.toLp 2 fun z => K k z.1 z.2.1 z.2.2 x

def Farray (k : X → Mat) (n : X → ℝ) (x : X) : Array4 :=
  WithLp.toLp 2 fun z => F k n z.1 z.2.1 z.2.2.1 z.2.2.2 x

def Garray (g k : X → Mat) (n : X → ℝ) (x : X) : Array3 :=
  WithLp.toLp 2 fun z => G g k n z.1 z.2.1 z.2.2 x

def Varray (g : X → Mat) (n : X → ℝ) (x : X) : Array2 :=
  WithLp.toLp 2 fun z => V g n z.1 z.2 x

def 𝒟array (g k : X → Mat) (x : X) : Array2 :=
  WithLp.toLp 2 fun z => 𝒟 g k z.1 z.2 x

def depth (g k : X → Mat) (n : X → ℝ) (x : X) := ‖D 2 g x‖ + ‖D 1 k x‖ + ‖D 2 n x‖

def error (g k : X → Mat) (n : X → ℝ) (x : X) :=
  depth g k n x + u g k x * (u g k x + v n x)

end Curvature.Restart.Exterior
