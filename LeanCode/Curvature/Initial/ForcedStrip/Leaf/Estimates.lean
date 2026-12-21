import Curvature.Initial.ForcedStrip.Leaf.Estimates.Complex

/-!
# Leaf embeddings and the first-order norm comparison

Items (P3)(i),(vii) of `st:initial-angular:setting`. Finite
horizontal sizes pick out the Sobolev inputs among the measurable
representatives. The two bounds from L¹ and L^(4/3) into negative
orders are imposed on smooth fields with finite right-hand norms. The first-order graph is completed from compact smooth tests
in the two indicated leaf L² norms, retaining the smooth comparison
for all finite right sides.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Leaf
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (leafLp Horizontal)

variable {r t : ℕ} (F : Phase) (g : Field) (w : Sphere) (s : ℝ)

/-- The two columns are indexed by the orthonormal leaf frame. -/
abbrev Columns (r t : ℕ) := Fin 2 → ComplexField r t

def derivativeColumns (u : ComplexField r t) : Columns r t := fun i I x =>
  (F.tensorD g w (part Complex.re u) x (F.leafFrame g w x i) I : ℂ) +
    Complex.I * (F.tensorD g w (part Complex.im u) x (F.leafFrame g w x i) I : ℂ)

def columnSize (d : Columns r t) (x : Ambient) :=
  √(∑ i, tensorSize g (d i) x ^ 2)

def columnNorm (d : Columns r t) := leafLp F g w s 2 (columnSize g d)

/-- Completion in the graph norm. The approximants are common to
all components, and convergence is of derivative arrays themselves. -/
def Completed (u : ComplexField r t) (d : Columns r t) : Prop :=
  MeasurableRow F w s u ∧ (∀ i, MeasurableRow F w s (d i)) ∧
  lpRow F g w s 2 u < ⊤ ∧ columnNorm F g w s d < ⊤ ∧
  ∃ v : ℕ → ComplexField r t, (∀ n, TestRow F w s (v n)) ∧
    Tendsto (fun n => lpRow F g w s 2 (v n - u)) atTop (𝓝 0) ∧
    Tendsto (fun n => columnNorm F g w s (derivativeColumns F g w (v n) - d))
      atTop (𝓝 0)

def FirstOrderGraph (u : ComplexField r t) (d : Columns r t) : Prop :=
  (SmoothRow F w s u ∧ d = derivativeColumns F g w u) ∨ Completed F g w s u d

structure Embeddings (CL : ℝ) (g : Field) (F : Phase) (w : Sphere) (s : ℝ)
    (u : ComplexField r t) : Prop where
  fourth : hRow F w s (1/2) u < ⊤ →
    lpRow F g w s 4 u ≤ ENNReal.ofReal CL * hRow F w s (1/2) u
  negative_half : SmoothRow F w s u → lpRow F g w s (4/3) u < ⊤ →
    hRow F w s (-1/2) u ≤ ENNReal.ofReal CL * lpRow F g w s (4/3) u
  negative_three_halves : SmoothRow F w s u → lpRow F g w s 1 u < ⊤ →
    hRow F w s (-3/2) u ≤ ENNReal.ofReal CL * lpRow F g w s 1 u
  fourth_power : lpRow F g w s 2 u < ⊤ → hRow F w s 1 u < ⊤ →
    lpRow F g w s 4 u ^ 4 ≤ ENNReal.ofReal CL * lpRow F g w s 2 u ^ 2 * hRow F w s 1 u ^ 2

structure Estimates (T : Types) (CL : ℝ) (g : Field) (F : Phase) : Prop where
  embedding : ∀ w s, s ∈ times 2 → ∀ {r t}, (r,t) ∈ T.members →
    ∀ u : ComplexField r t, MeasurableRow F w s u → Embeddings CL g F w s u
  scalar : ∀ w s, s ∈ times 2 → ∀ φ : Ambient → ℂ,
    AEStronglyMeasurable (pull F w s φ) volume → hSize F w s (3/2) φ < ⊤ →
      eLpNorm (pull F w s φ) ⊤ (F.chartArea g w s) ≤ ENNReal.ofReal CL * hSize F w s (3/2) φ
  extend : ∀ w s, s ∈ times 2 → ∀ {r t}, (r,t) ∈ T.members →
    ∀ u : ComplexField r t, MeasurableRow F w s u → hRow F w s 1 u < ⊤ →
      ∃ d : Columns r t, Completed F g w s u d
  first : ∀ w s, s ∈ times 2 → ∀ {r t}, (r,t) ∈ T.members →
    ∀ (u : ComplexField r t) (d : Columns r t), FirstOrderGraph F g w s u d →
      lpRow F g w s 2 u < ⊤ → columnNorm F g w s d < ⊤ →
      hRow F w s 1 u ≤ ENNReal.ofReal CL * (lpRow F g w s 2 u + columnNorm F g w s d)
  derivative : ∀ w s, s ∈ times 2 → ∀ {r t}, (r,t) ∈ T.members →
    ∀ (u : ComplexField r t) (d : Columns r t), FirstOrderGraph F g w s u d →
      hRow F w s 1 u < ⊤ → columnNorm F g w s d ≤ ENNReal.ofReal CL * hRow F w s 1 u

theorem Estimates.smooth {T : Types} {CL : ℝ} (h : Estimates T CL g F)
    (hs : s ∈ times 2) (ht : (r,t) ∈ T.members) {u : ComplexField r t}
    (hu : SmoothRow F w s u) : Embeddings CL g F w s u :=
  h.embedding w s hs ht u fun i => ((hu i).pull_continuous hs).aestronglyMeasurable

end Curvature.Initial.ForcedStrip.Leaf
