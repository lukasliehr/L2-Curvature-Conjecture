import Curvature.Coulomb.Setting.Values
import Curvature.Coulomb.Window.Paths
import Curvature.Elliptic.Conventions.Spaces
import Curvature.Optical.Lapse.Leaf.Regular
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Collars in the normalized initial labels

Definition `st:fm039-2:reference-collars`. A framed normal product `[0,S] × ℝ³` is covered by
finitely many closed time intervals. On each of them the coefficients are smooth paths into the
bounded and the square integrable spaces of every order, and the frame is a Fermi frame rotated by
the exponential of a skew field. Fields over one interval have derivatives within it.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Bel (ChartPoint)
open Connection.Buffer (Path)
open Coulomb (Mat₃ Skew₃)
open Coulomb.Window (BoundedPath SobolevPath)
open Harmonic (X)
open Optical.Lapse (Framed)
open Sobolev (axis classicalGradient)

variable {S : ℝ} (B : Framed S)

/-- The Cartesian array `(g_ij)` at time t. -/
def metricArray (t : ℝ) (x : X) : Mat₃ := Matrix.of fun i j => B.g (t,x) (axis i) (axis j)

/-- The Cartesian array `(k_ij)` at time t. -/
def secondArray (t : ℝ) (x : X) : Mat₃ := Matrix.of fun i j => B.k (t,x) (axis i) (axis j)

/-- The basis `(T,∂₁,∂₂,∂₃)`. -/
def mixedBasis (z : ChartPoint) : Fin 4 → ChartPoint := Fin.cons (B.T z) fun i => (0,axis i)

/-- The array of all covariant spacetime curvature components in the basis `(T,∂₁,∂₂,∂₃)`. -/
def curvatureArray (t : ℝ) (x : X) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  WithLp.toLp 2 fun a => B.four (t,x) (mixedBasis B (t,x) a.1) (mixedBasis B (t,x) a.2.1)
    (mixedBasis B (t,x) a.2.2.1) (mixedBasis B (t,x) a.2.2.2)

/-- The spacetime covariant derivative of a field over `[a,b] × ℝ³`, one sided at both ends. -/
def windowDerivative (a b : ℝ) (Y : ChartPoint → ChartPoint) (z u : ChartPoint) : ChartPoint :=
  fderivWithin ℝ Y (Icc a b ×ˢ univ) z u + B.Γ z u (Y z)

/-- The Cartesian components of three spatial fields, one field in each column. -/
def columns (F : Fin 3 → ChartPoint → X) (t : ℝ) (x : X) : Mat₃ := Matrix.of fun r a => F a (t,x) r

/-- Items (2) and (3) of the definition of a collar cover, on the time interval `[a,b]`. The
constants are the lower bound `c` of the lapse and the comparison constant `P` of the metric. -/
structure Collar (a b : ℝ) where
  c : ℝ
  P : ℝ
  c_pos : 0 < c
  one_le : 1 ≤ P
  lapse : ∀ t ∈ Icc a b, ∀ x : X, c ≤ B.n (t,x) ∧ B.n (t,x) ≤ 1
  comparable : ∀ t ∈ Icc a b, ∀ x v : X,
    P⁻¹ * ‖v‖^2 ≤ B.g (t,x) v v ∧ B.g (t,x) v v ≤ P * ‖v‖^2
  bounded_metric : ∀ q, BoundedPath a b ⊤ q (metricArray B)
  bounded_inverse : ∀ q, BoundedPath a b ⊤ q fun t x => (metricArray B t x)⁻¹
  bounded_lapse : ∀ q, BoundedPath a b ⊤ q fun t x => B.n (t,x)
  bounded_reciprocal : ∀ q, BoundedPath a b ⊤ q fun t x => (B.n (t,x))⁻¹
  metric_path : ∀ q, SobolevPath a b ⊤ q fun t => classicalGradient (metricArray B t)
  lapse_path : ∀ q, SobolevPath a b ⊤ q fun t => classicalGradient fun x : X => B.n (t,x)
  second_path : ∀ q, SobolevPath a b ⊤ q (secondArray B)
  curvature_path : ∀ q, SobolevPath a b ⊤ q (curvatureArray B)
  tail : Tendsto (fun R : ℝ => ⨆ t ∈ Icc a b,
    eLpNorm (fun x => metricArray B t x - 1) ⊤ (volume.restrict {x : X | R < ‖x‖}) +
      eLpNorm (classicalGradient (metricArray B t)) 3 (volume.restrict {x : X | R < ‖x‖}))
    atTop (𝓝 0)
  F : Fin 3 → ChartPoint → X
  φ : ChartPoint → Mat₃
  smooth_F : ∀ i, ContDiffOn ℝ ∞ (F i) (Icc a b ×ˢ univ)
  smooth_φ : ContDiffOn ℝ ∞ φ (Icc a b ×ˢ univ)
  orthonormal : ∀ z ∈ Icc a b ×ˢ univ, ∀ i k, B.g z (F i z) (F k z) = if i = k then 1 else 0
  skew : ∀ z ∈ Icc a b ×ˢ univ, φ z ∈ Skew₃
  fermi : ∀ z ∈ Icc a b ×ˢ univ, ∀ i, windowDerivative B a b (fun y => (0,F i y)) z (B.T z) =
    B.metric z (B.derivative B.T z (B.T z)) (0,F i z) • B.T z
  rotation : ∀ z ∈ Icc a b ×ˢ univ, ∀ i : Fin 3,
    B.e i.succ z = ∑ m, NormedSpace.exp (φ z) m i • ((0,F m z) : ChartPoint)
  frame_path : ∀ q, SobolevPath a b ⊤ q fun t => classicalGradient (columns F t)
  angle_path : ∀ q, SobolevPath a b ⊤ q fun t => classicalGradient fun x : X => φ (t,x)
  angle_elliptic : ∀ i k, ∃ Φ : ℝ → Elliptic.X ℝ ℝ, Path a b ⊤ Φ ∧
    ∀ t ∈ Icc a b, (Φ t).value =ᵐ[volume] fun x : X => φ (t,x) i k

/-- **Definition** `st:fm039-2:reference-collars`. A collar cover of a framed normal product over
`[0,S]`: at least one closed interval, each of positive length, with union `[0,S]`. -/
structure CollarCover where
  N : ℕ
  a : Fin N → ℝ
  b : Fin N → ℝ
  nonempty : 1 ≤ N
  lt : ∀ j, a j < b j
  cover : ⋃ j, Icc (a j) (b j) = Icc 0 S
  collar : ∀ j, Collar B (a j) (b j)

end Curvature.Strategy.NormalGraph
