import Curvature.Geometry.AlongMap
import Curvature.Geometry.ParameterRegularity.Basic
import Curvature.Geometry.RicciPolynomial.Basic
import Curvature.Geometry.RicciFrames

/-!
# Normal evolution in time-dependent slice coordinates

Lemma 10.50 (`st:fd010-1:normal-second-form`). Use arbitrary open
parameter domains in time times Euclidean space and the actual
ambient tangent spaces. Spatial derivatives of the lapse are taken at
fixed time. No time derivative of the lapse is required.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.NormalEvolution

open RicciCoordinates (Mat)
open AlongMap (Field velocity D part coords)

variable {d : ℕ}

abbrev Param (d : ℕ) := ℝ × Sobolev.Domain d

def time (d : ℕ) : Param d := (1,0)

def space (i : Fin d) : Param d := (0,Sobolev.axis i)

def contract (G B : Mat d) : ℝ := ∑ i, ∑ j, G⁻¹ i j * B i j

def normSq (G K : Mat d) : ℝ := contract G (K * G⁻¹ * K)

/-- The Levi-Civita coefficients in the spatial coordinates, using the
first-derivative formula for the Christoffel symbols. -/
def connection (G : Param d → Mat d) (x : Param d) (k i j : Fin d) : ℝ :=
  RicciCoordinates.G (G x)⁻¹ (fun a => Matrix.of fun b c =>
    part (space a) (fun y => G y b c) x) k i j

def hessian (G : Param d → Mat d) (n : Param d → ℝ) (x : Param d) : Mat d :=
  Matrix.of fun i j => part (space i) (part (space j) n) x -
    ∑ k, connection G x k i j * part (space k) n x

def laplacian (G : Param d → Mat d) (n : Param d → ℝ) (x : Param d) : ℝ :=
  contract (G x) (hessian G n x)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ, E)

abbrev tangent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (X : Param d → M) (i : Fin d) : Field E X := velocity E X (space i)

def metric (g : BilinearField I M) (X : Param d → M) (x : Param d) : Mat d :=
  Matrix.of fun i j => g (X x) (tangent E X i x) (tangent E X j x)

variable [IsManifold 𝓘(ℝ, E) ∞ M] {g : BilinearField 𝓘(ℝ, E) M} {X : Param d → M}

def second (hg : SmoothMetric I g) (T : Field E X) (x : Param d) : Mat d :=
  Matrix.of fun i j => -g (X x) (D hg (space i) T x) (tangent E X j x)

def mean (hg : SmoothMetric I g) (T : Field E X) (x : Param d) : ℝ :=
  contract (metric g X x) (second hg T x)

def electric (hg : SmoothMetric I g) (T : Field E X) (x : Param d) : Mat d :=
  Matrix.of fun i j => hg.four (X x) (T x) (tangent E X i x) (T x) (tangent E X j x)

/-- A positive Gram matrix is the pointwise spacelike condition on the
given coordinate immersion. The calculation does not use global
injectivity of the parametrization. -/
structure Data (g : BilinearField I M) (O : Set (Param d)) (X : Param d → M)
    (T : Field E X) (n : Param d → ℝ) : Prop where
  dimension : finrank ℝ E = d + 1
  isOpen : IsOpen O
  continuous : ContinuousOn X O
  map : ∀ χ ∈ maximalAtlas I ∞ M, Parameter.OnBoxes (O ∩ X ⁻¹' χ.source) (χ ∘ X)
  normal : ∀ χ ∈ maximalAtlas I ∞ M, Parameter.OnBoxes (O ∩ X ⁻¹' χ.source) (coords χ T)
  lapse : ∀ t, ContDiffOn ℝ ∞ (fun y => n (t,y)) ((fun y => (t,y)) ⁻¹' O)
  spacelike : ∀ x ∈ O, (metric g X x).PosDef
  unit : ∀ x ∈ O, g (X x) (T x) (T x) = -1
  orthogonal : ∀ x ∈ O, ∀ i, g (X x) (T x) (tangent E X i x) = 0
  speed : ∀ x ∈ O, velocity E X (time d) x = n x • T x

end Curvature.NormalEvolution
