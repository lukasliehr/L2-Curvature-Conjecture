import Curvature.Graph.Intrinsic.Embedding.Basic
import Curvature.Graph.Ordered.Geometry.Chart
import Curvature.Graph.Jacobi.Product

/-!
# Product chart of a graph

The inverse clock supplies a common normal. Push it into the
product chart and retain the spatial label differential exactly.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped Manifold ContDiff Topology Curvature.NormalFoliation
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


def read (f : J × Y → I) (s : J) (c : OpenPartialHomeomorph Y X) (x : X) :=
  (f (s,c.symm x)).val

include h in
omit [IsManifold S ∞ Y] in
theorem slice_smooth (s : J) :
    ContMDiff S R₁ ∞ (fun y => (f (s,y)).val) :=
  h.height_smooth.comp (NormalFoliation.leaf_smooth s)

include h hc in
omit [IsManifold S ∞ Y] in
theorem read_smooth : ContDiffOn ℝ ∞ (read f s c) c.target :=
  contMDiffOn_iff_contDiffOn.mp ((slice_smooth h s).comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas hc))

include hy in
omit [IsManifold S ∞ Y] [ChartedSpace X Y] in
theorem read_apply : read f s c (c y) = (f (s,y)).val := by rw [read,c.left_inv hy]

include hy in
omit [IsManifold S ∞ Y] [ChartedSpace X Y] in
theorem source (a : I) : graph f s y ∈ (box a c).source := by
  rw [box_source]
  exact ⟨mem_univ _,hy⟩

include h hc hy in
theorem tangent_push (a : I) (v : TangentSpace S y) :
    differential (box_atlas a hc) (source (f := f) s hy a)
        (mfderiv S A₄ (graph f s) y v) =
      lift (fderiv ℝ (read f s c) (c y)) (differential hc hy v) := by
  have hf := (slice_smooth h s).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  rw [NormalFoliation.box_deriv a hc,Jacobi.lift_apply]
  have hd := Ordered.graph_derivative (q := fun w => f (s,w)) hf y v
  change mfderiv S A₄ (graph f s) y v = _ at hd
  rw [hd]
  exact Prod.ext (Ordered.slope_apply hf hc hy v).symm rfl

include hc hy in
theorem time_push (a : I) :
    differential (box_atlas a hc) (source (f := f) s hy a) (timeField X _) =
      NormalFoliation.time X := by
  rw [NormalFoliation.box_deriv a hc]
  exact Prod.ext rfl (map_zero _)

include hc hy in
theorem product_metric (a : I) (u v : TangentSpace A₄ (graph f s y)) :
    let b := box a c
    let D := differential (box_atlas a hc) (source (f := f) s hy a)
    d.metric (graph f s y) u v =
      coefficients b d.metric ((f (s,y)).val,c y) (D u) (D v) := by
  intro b D
  change _ = coefficients (box a c) d.metric (box a c (graph f s y)) _ _
  rw [coefficients_apply (box_atlas a hc) (source s hy a)]
  simp only [D,ContinuousLinearEquiv.symm_apply_apply]

end Curvature.Graph.Intrinsic
