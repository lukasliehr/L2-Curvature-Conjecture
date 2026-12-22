import Curvature.Initial.CapIncrements
import Curvature.Initial.CapTests
import Curvature.Initial.RowFields.Metric
import Curvature.Initial.Differentiate
import Curvature.Initial.Transverse
import Curvature.Initial.Rectangular

/-!
# One side and one choice of multiplier for the transverse cap estimate
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

/-- The two choices of symbol have their own sizes. The constant
symbol has D = 1 and E = 0. No estimates on the other side's symbol
are needed here. -/
structure Data (P : Pair) (s t : Side P.caps) (b : Symbol P.G.R₀)
    (D E K Cco cT : ℝ) (A : Mat 3) : Prop where
  size : 1 ≤ D
  nonneg : 0 ≤ E
  lower : E ≤ D
  one : 1 ≤ K
  positive : 0 < Cco
  transverse : 0 < cT
  smooth : ContMDiff I 𝓘(ℝ,ℂ) ∞ b.value
  value : S1 P.G b D
  synthesis : S2 P.G b D normalization K s
  derivative : S3 P.G b E
  trace : s.C2 P.G normalization Cco
  normal : NormalHessian P.G P.C₁
  matrix : Transverse P.G s t (cT * P.d) A

def output (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (f : s.inputs) :=
  normalization • s.T P.G (weighted P.G b 1) f

def tangent (P : Pair) (s : Side P.caps) (A : Mat 3) := Z P.G s.center A

def amplitude (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (A : Mat 3) : Amplitude :=
  fun z => fderiv ℝ (fun x => weighted P.G b 1 (x,z.2)) z.1 (tangent P s A z.1)

def increment (P : Pair) (s : Side P.caps) (j : Fin 3) (z : Space × Sphere) :=
  (P.caps.scale⁻¹ • (P.G.N z.2 z.1 - P.G.N s.center z.1)) j

def coefficient (P : Pair) (s : Side P.caps) (A : Mat 3) (x : Space) (j : Fin 3) :=
  P.G.metric.dot x (tangent P s A x) (axis j)

def leading (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (j : Fin 3) : Amplitude :=
  fun z => b.value z * (increment P s j z : ℂ)

def rate (P : Pair) (s : Side P.caps) (b : Symbol P.G.R₀) (A : Mat 3) (f : s.inputs)
    (x : Space) := fderiv ℝ (output P s b f) x (tangent P s A x)

end Curvature.Initial.CapFactor
