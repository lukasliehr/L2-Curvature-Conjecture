import Curvature.Restart.Norms
import Curvature.Harmonic.WeakMetric

/-!
# Exterior slice and compact multiplier

Lemma 133.11 (`st:fm204-2:weighted-exterior`). Matrix lengths
always use all nine entries. The lapse equation uses the actual
coordinate connection and inverse metric. A multiplier on the
exterior is represented by its zero extension.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

abbrev Mat := RicciCoordinates.Mat 3
abbrev Idx := Fin 3

def u (g k : X → Mat) (x : X) := ‖D 1 g x‖ + ‖k x‖
def v (n : X → ℝ) (x : X) := ‖D 1 n x‖

def Z (g k : X → Mat) (m : X → ℝ) (R : ℝ) :=
  1 + lp (exterior R) (fun x => m x • D 2 g x) 2 +
    lp (exterior R) (fun x => m x • D 1 k x) 2

def kNormSq (g k : X → Mat) (x : X) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ c, (g x)⁻¹ i a * (g x)⁻¹ j c * k x i j * k x a c

def kSquare (g k : X → Mat) (i j : Idx) (x : X) : ℝ :=
  ∑ a, ∑ c, (g x)⁻¹ a c * k x i a * k x j c

def nHess (g : X → Mat) (n : X → ℝ) (i j : Idx) (x : X) : ℝ :=
  part i (part j n) x - ∑ l, Γ g l i j x * part l n x

structure Slice (R Λ M : ℝ) (g k : X → Mat) (n : X → ℝ) : Prop where
  radius : 1 ≤ R
  metric : RicciCoordinates.Comparable (exterior R) Λ g
  one : 1 ≤ M
  g_smooth : ContDiffOn ℝ ∞ g (exterior R)
  k_smooth : ContDiffOn ℝ ∞ k (exterior R)
  n_smooth : ContDiffOn ℝ ∞ n (exterior R)
  symm : ∀ x ∈ exterior R, (k x).IsSymm
  range : ∀ x ∈ exterior R, n x ∈ Ioc 0 1
  equation : ∀ x ∈ exterior R, (∑ i, ∑ j, (g x)⁻¹ i j * nHess g n i j x) = n x * kNormSq g k x
  size : lp (exterior R) (u g k + v n) 2 + lp (exterior R) (u g k + v n) ⊤ ≤ ENNReal.ofReal M

structure Multiplier (R M : ℝ) (m : X → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ m (exterior R)
  nonneg : ∀ x ∈ exterior R, 0 ≤ m x
  compact : HasCompactSupport m
  support : tsupport m ⊆ exterior R
  gradient : ∀ x ∈ exterior R, ‖D 1 m x‖ ≤ M

end Curvature.Restart.Exterior
