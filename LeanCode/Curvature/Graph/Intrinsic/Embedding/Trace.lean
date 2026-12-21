import Curvature.Graph.Intrinsic.Embedding.Second
import Curvature.Graph.Intrinsic.Embedding.Gram

/-!
# Trace in a fixed spatial label

The same basis of the tangent space is used for the inverse
induced Gram matrix and both second-form indices.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Intrinsic
open Harmonic (X)
open NormalFoliation (Data)
open NormalFoliation.Data (timeField)

local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "b₀" => Initial.basis
local notation "R₁" => 𝓘(ℝ,ℝ)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y]
    {J I : Opens ℝ} {f : J × Y → I} (h : Clock.Ordered X f)
    (d : Data (E := X) I Y) (hs : Clock.Spacelike d f) (s : J)
    {c : OpenPartialHomeomorph Y X} {y : Y} (hc : c ∈ maximalAtlas S ∞ Y)
    (hy : y ∈ c.source)

open Atlas
open NormalFoliation (box box_source box_atlas)
open Sobolev (axis)
open Jacobi (lift row)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000


def labelBasis (hc : c ∈ maximalAtlas S ∞ Y) (hy : y ∈ c.source) :
    Basis (Fin 3) ℝ (TangentSpace S y) := (b₀).map (differential hc hy).symm.toLinearEquiv

omit [IsManifold S ∞ Y] in
theorem labelBasis_apply (i : Fin 3) :
    labelBasis hc hy i = (differential hc hy).symm (axis i) := by
  rw [labelBasis,Basis.map_apply,Jacobi.basis_axis]
  rfl

theorem label_inverse {g : BilinearField S Y} (hg : IsRiemannian S g) :
    Initial.inverseGram hg (labelBasis hc hy) = (Harmonic.metricMatrix c g (c y))⁻¹ := by
  rw [Initial.inverseGram]
  apply congrArg Inv.inv
  ext i j
  rw [Matrix.of_apply,labelBasis_apply,labelBasis_apply,Harmonic.metricMatrix,
    Matrix.of_apply,coefficients_apply hc hy]
  rfl

include hs hc hy

theorem trace_in_wave {G : MetricField} {Z : WaveMap} {V : Set Param} {O : Set Einstein.X}
    (a : I) (P : Chart.MetricPullbackOn Z (coefficients (box a c) d.metric) G V V O)
    (hz : ((f (s,y)).val,c y) ∈ V)
    (ht : G (Z ((f (s,y)).val,c y)) (timeVector Z ((f (s,y)).val,c y))
      (timeVector Z ((f (s,y)).val,c y)) < 0)
    (hp : (induced G Z ((f (s,y)).val,c y) (fderiv ℝ (read f s c) (c y))).PosDef) :
    let r := read f s c
    let H := spacelike h d hs s
    Initial.trace H.spatial H.k y =
      jetMean G Z (r (c y),c y) (fderiv ℝ r (c y)) (fderiv ℝ (fderiv ℝ r) (c y)) := by
  intro r H
  rw [Initial.trace_components _ _ (labelBasis hc hy),label_inverse,
    gram_pull h d s hc hy a P hz,jetMean,show r (c y) = _ from read_apply (f := f) s hy]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  rw [labelBasis_apply,labelBasis_apply]
  exact second_in_wave h d hs s hc hy a P hz ht hp i j

end Curvature.Graph.Intrinsic
