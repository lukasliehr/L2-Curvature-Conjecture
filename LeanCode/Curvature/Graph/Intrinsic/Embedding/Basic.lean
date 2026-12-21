import Curvature.Graph.Clock
import Curvature.Geometry.Constraints.Spacelike

/-!
# The embedded slice of an ordered family

For `st:a15-induced:persistence`, keep the entire initial label
manifold as the slice. The inclusion uses the original height
function, and the normal is obtained from the graph clock.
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
local notation "b₀" => Initial.basis
local notation "R₁" => 𝓘(ℝ,ℝ)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y]
    {J I : Opens ℝ} {f : J × Y → I} (h : Clock.Ordered X f)
    (d : Data (E := X) I Y) (hs : Clock.Spacelike d f) (s : J)


def graph (f : J × Y → I) (s : J) (y : Y) := (f (s,y),y)

def N (h : Clock.Ordered X f) (d : Data (E := X) I Y) (s : J) (y : Y) :
    TangentSpace A₄ (graph f s y) := Curvature.normal A₄ d.metric h.theta (graph f s y)

omit [TopologicalSpace Y] [ChartedSpace X Y] [IsManifold S ∞ Y] in
theorem in_image (y : Y) : graph f s y ∈ range (Clock.graphMap f) := ⟨(s,y),rfl⟩

theorem on_level (y : Y) : h.theta (graph f s y) = s.val := h.theta_apply (s,y)

include h in
omit [IsManifold S ∞ Y] in
theorem smooth_graph : ContMDiff S A₄ ∞ (graph f s) :=
  h.graph_smooth.comp (NormalFoliation.leaf_smooth s)

include h in
omit [IsManifold S ∞ Y] in
theorem embedding : Topology.IsEmbedding (graph f s) :=
  Topology.IsEmbedding.of_comp (smooth_graph h s).continuous continuous_snd
    Topology.IsEmbedding.id

include hs in
theorem timelike (y : Y) : clockSquare A₄ d.metric h.theta (graph f s y) < 0 :=
  (h.past d hs _ (in_image s y)).1

include hs in
theorem unit (y : Y) : d.metric (graph f s y) (N h d s y) (N h d s y) = -1 :=
  Curvature.normal_unit (timelike h d hs s y)

theorem orthogonal (y : Y) (v : TangentSpace S y) :
    d.metric (graph f s y) (N h d s y) (mfderiv S A₄ (graph f s) y v) = 0 := by
  apply d.smooth.normal_orthogonal
  have hh := mfderiv_comp_apply y (h.graph_smooth.mdifferentiable (by simp) (s,y))
    ((NormalFoliation.leaf_smooth (E := X) s).mdifferentiable (by simp) y) v
  rw [NormalFoliation.leaf_deriv] at hh
  change mfderiv S A₄ (graph f s) y v = _ at hh
  rw [hh]
  exact h.theta_derivative (s,y) (0,v)

include hs in
theorem future (y : Y) : d.orientation.future (graph f s y) (N h d s y) := by
  have ht := timelike h d hs s y
  have hv := (h.past d hs _ (in_image s y)).2.2
  refine ⟨(unit h d hs s y).trans_lt (by norm_num),?_⟩
  have hh : d.metric (graph f s y) (-Curvature.gradient A₄ d.metric h.theta (graph f s y))
      (timeField X _) < 0 := hv.2
  rw [map_neg,neg_apply] at hh
  rw [N,Curvature.normal,map_smul,smul_apply,smul_eq_mul]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (lapse_pos ht)) (neg_lt_zero.mp hh)

end Curvature.Graph.Intrinsic
