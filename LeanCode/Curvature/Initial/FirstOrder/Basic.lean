import Curvature.Initial.GraphMeasures.Region
import Curvature.Initial.SpatialBounds.Fields

/-!
# Component estimates for ambient tensors

The analytic part of `st:fd067-1:graph-first-order` uses the real
Cartesian component functions and the intrinsic lengths u and v of
the tensor and its covariant derivative. A complexification includes
both real and imaginary component slots. K is uniform at fixed type.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Field Plane Ambient Label Φ)
open Continuity (times box region dV area)
open SpatialBounds (partialLength)

variable {ι : Type*} [Fintype ι]

structure Components (b : ℝ) (g : Field) (f : Label → ℝ) (T : ι → Ambient → ℝ)
    (u v : Ambient → ℝ) (K : ℝ) : Prop where
  one : 1 ≤ K
  length : ContinuousOn u (region b f)
  derivative : ContinuousOn v (region b f)
  nonneg : ∀ x ∈ region b f, 0 ≤ u x
  derivative_nonneg : ∀ x ∈ region b f, 0 ≤ v x
  square : ContDiffOn ℝ 1 (fun x => u x ^ 2) (region b f)
  compatibility : ∀ x ∈ interior (region b f),
    ‖fderiv ℝ (fun y => u y ^ 2) x‖ ≤ 4 * u x * v x
  smooth : ∀ i, ContDiffOn ℝ 1 (T i) (region b f)
  upper : ∀ i x, x ∈ region b f → |T i x| ≤ K * u x
  lower : ∀ x ∈ region b f, u x ≤ K * (∑ i, |T i x|)
  partial_bound : ∀ i x, x ∈ interior (region b f) →
    ‖fderiv ℝ (T i) x‖ ≤ K * (v x + partialLength g x * u x)

def stripVolume (b : ℝ) (g : Field) (f : Label → ℝ) := (dV g).restrict (region b f)
def energy (b : ℝ) (g : Field) (f : Label → ℝ) (u v : Ambient → ℝ) :=
  eLpNorm u 2 (stripVolume b g f) + eLpNorm v 2 (stripVolume b g f)

def leaf (g : Field) (f : Label → ℝ) (u : Ambient → ℝ) (p : ℝ≥0∞) (s : ℝ) :=
  eLpNorm (fun y => u (Φ f (s,y))) p (area g f s)

def supLeaf (b : ℝ) (g : Field) (f : Label → ℝ) (u : Ambient → ℝ) (p : ℝ≥0∞) :=
  ⨆ s ∈ times b, leaf g f u p s

end Curvature.Initial.FirstOrder
