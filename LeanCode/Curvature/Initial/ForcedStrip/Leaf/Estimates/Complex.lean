import Curvature.Initial.ForcedStrip.Leaf.Estimates.Classes

/-!
# Complex component functions and metric lengths on a leaf

For (P3) of `st:initial-angular:setting`, complexification acts on
the actual Cartesian components. The Fourier scale sums component
norms, and the metric combines the real and imaginary lengths in
quadrature. Restricting to real inputs needs no change of constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Leaf
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Norms (Horizontal size leafH leafLp components componentsH magnitude)

abbrev Components (ι : Type*) := ι → Ambient → ℂ
abbrev ComplexField (r t : ℕ) := Components (Slot r t)

variable {ι : Type*} {r t : ℕ} {ρ : ℝ} (F : Phase) (g : Field) (w : Sphere) (s : ℝ)

def pull (f : Ambient → ℂ) (y : Plane) := f (F.X w (s,y))

def hSize (ρ : ℝ) (f : Ambient → ℂ) := size ρ (pull F w s f)

def hRow [Fintype ι] (ρ : ℝ) (u : Components ι) := ∑ i, hSize F w s ρ (u i)

def RepresentsC (u : Components ι) (z : Row ι ρ) : Prop :=
  ∀ i, Norms.Represents (pull F w s (u i)) (z i)

def MeasurableRow (u : Components ι) : Prop :=
  ∀ i, AEStronglyMeasurable (pull F w s (u i)) volume

def SmoothRow (u : Components ι) : Prop := ∀ i, Smooth F w s (u i)

def TestRow (u : Components ι) : Prop := ∀ i, Test F w s (u i)

def part (proj : ℂ → ℝ) (u : ComplexField r t) (x : Ambient) : AmbientTensor r t :=
  WithLp.toLp 2 fun i => proj (u i x)

def combined (a b : ℝ) := √(a^2 + b^2)

def tensorSize (u : ComplexField r t) (x : Ambient) :=
  combined (magnitude g (part Complex.re u) x) (magnitude g (part Complex.im u) x)

def lpRow (p : ℝ≥0∞) (u : ComplexField r t) :=
  leafLp F g w s p (tensorSize g u)

def ofReal (u : ι → Ambient → ℝ) : Components ι := fun i x => (u i x : ℂ)

theorem hRow_ofReal [Fintype ι] (u : ι → Ambient → ℝ) :
    hRow F w s ρ (ofReal u) = componentsH F w s ρ u := rfl

theorem hRow_eq [Fintype ι] {u : Components ι} {z : Row ι ρ}
    (hu : RepresentsC F w s u z) : hRow F w s ρ u = rowSize z :=
  Finset.sum_congr rfl fun i _ => (hu i).size_eq

theorem tensorSize_ofReal (u : Ambient → AmbientTensor r t) :
    tensorSize g (ofReal (components u)) = magnitude g u := by
  have hr : part Complex.re (ofReal (components u)) = u := rfl
  have hi : part Complex.im (ofReal (components u)) = 0 := rfl
  funext x
  rw [tensorSize,hr,hi,combined]
  have hz : magnitude g (0 : Ambient → AmbientTensor r t) x = 0 := by
    simp [magnitude,Norms.length,Norms.change]
  rw [hz,zero_pow (by decide : 2 ≠ (0:ℕ)),add_zero,magnitude,Real.sqrt_sq (Norms.length_nonneg _ _)]

theorem lpRow_ofReal (p : ℝ≥0∞) (u : Ambient → AmbientTensor r t) :
    lpRow F g w s p (ofReal (components u)) = leafLp F g w s p (magnitude g u) := by
  rw [lpRow,tensorSize_ofReal]

end Curvature.Initial.ForcedStrip.Leaf
