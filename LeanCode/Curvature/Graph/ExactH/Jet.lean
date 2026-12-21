import Curvature.Graph.ExactH.Basic
import Curvature.Calculus.MatrixBounds

/-!
# Pointwise data for graph immersions

For `st:graph-a:exact-H` the real-time tangent is the timelike
reference. The induced form, projected normal and second derivative
expression are evaluated at a point and a prescribed first jet.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)

abbrev Param := ℝ × X
abbrev WaveMap := Param → Einstein.X

def timeVector (Z : WaveMap) (z : Param) := fderiv ℝ Z z (1,0)

def tangent (Z : WaveMap) (z : Param) (p : Slope) (i : Fin 3) :=
  fderiv ℝ Z z (0,axis i) + p (axis i) • timeVector Z z

def induced (G : MetricField) (Z : WaveMap) (z : Param) (p : Slope) : RicciCoordinates.Mat 3 :=
  Matrix.of fun i j => G (Z z) (tangent Z z p i) (tangent Z z p j)

def tangential (G : MetricField) (Z : WaveMap) (z : Param) (p : Slope) : Einstein.X :=
  ∑ i, ∑ j, ((induced G Z z p)⁻¹ i j * G (Z z) (tangent Z z p j) (timeVector Z z)) •
    tangent Z z p i

def projected (G : MetricField) (Z : WaveMap) (z : Param) (p : Slope) :=
  timeVector Z z - tangential G Z z p

def normal (G : MetricField) (Z : WaveMap) (z : Param) (p : Slope) :=
  let v := projected G Z z p
  (Real.sqrt (-G (Z z) v v))⁻¹ • v

def secondJet (G : MetricField) (Z : WaveMap) (z : Param) (p : Slope) (H : Hess)
    (i j : Fin 3) : Einstein.X :=
  let B := fderiv ℝ (fderiv ℝ Z) z
  H (axis i) (axis j) • timeVector Z z +
    B (0,axis i) (0,axis j) + p (axis j) • B (1,0) (0,axis i) +
    p (axis i) • B (1,0) (0,axis j) + (p (axis i) * p (axis j)) • B (1,0) (1,0) +
    Chart.christoffel G (Z z) (tangent Z z p i) (tangent Z z p j)

def jetMean (G : MetricField) (Z : WaveMap) (z : Param) (p : Slope) (H : Hess) : ℝ :=
  ∑ i, ∑ j, (induced G Z z p)⁻¹ i j *
    G (Z z) (normal G Z z p) (secondJet G Z z p H i j)

def mean (G : MetricField) (Z : WaveMap) (f : X → ℝ) (x : X) : ℝ :=
  let N := fun y => normal G Z (f y,y) (fderiv ℝ f y)
  let z := (f x,x)
  let p := fderiv ℝ f x
  ∑ i, ∑ j, (induced G Z z p)⁻¹ i j *
    (-G (Z z) (fderiv ℝ N x (axis i) +
      Chart.christoffel G (Z z) (tangent Z z p i) (N x)) (tangent Z z p j))

end Curvature.Graph
