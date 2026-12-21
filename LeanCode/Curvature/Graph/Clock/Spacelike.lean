import Curvature.Graph.Clock.Basic

/-!
# The spatial differential of a spacelike family

The lapse and spatial metric are evaluated at the moving point,
with no restriction on the time variation of the metric.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped Manifold ContDiff Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Clock

open NormalFoliation (Data time space)
open NormalFoliation.Data (timeField)

local notation "R" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {J I : Opens ℝ} {f : J × M → I}

local notation "S" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,ℝ × E)


def Spacelike (d : Data (E := E) I M) (f : J × M → I) : Prop :=
  ∀ (s : J) (x : M) (v : TangentSpace S x), v ≠ 0 →
    0 < inducedField S A (fun y => (f (s,y),y)) d.metric x v v

def spatialGradient (d : Data (E := E) I M) (f : J × M → I) (q : J × M) :
    TangentSpace S q.2 :=
  Curvature.gradient S (d.h (f q)) (fun y => height f (q.1,y)) q.2

namespace Ordered
variable (h : Ordered E f) (d : Data (E := E) I M)
include h

theorem spatial_pairing (q : J × M) (v : TangentSpace S q.2) :
    d.h (f q) q.2 (spatialGradient d f q) v = slope E f q v := by
  rw [spatialGradient,(d.riemannian (f q) (f q).property).toSmoothMetric.gradient_pairing]
  have ha := NormalFoliation.leaf_smooth (E := E) (M := M) q.1
  have he := mfderiv_comp_apply q.2 (h.height_smooth.mdifferentiable (by simp) q)
    (ha.mdifferentiable (by simp) q.2) v
  rw [NormalFoliation.leaf_deriv] at he
  exact he

omit [FiniteDimensional ℝ E] in
theorem slice_derivative (q : J × M) (v : TangentSpace S q.2) :
    mfderiv S A (fun y => (f (q.1,y),y)) q.2 v = (slope E f q v,v) := by
  have ha := NormalFoliation.leaf_smooth (E := E) (M := M) q.1
  have he := mfderiv_comp_apply q.2 (h.graph_smooth.mdifferentiable (by simp) q)
    (ha.mdifferentiable (by simp) q.2) v
  rw [NormalFoliation.leaf_deriv,h.derivative] at he
  exact he

theorem slice_metric (q : J × M) (v : TangentSpace S q.2) :
    inducedField S A (fun y => (f (q.1,y),y)) d.metric q.2 v v =
      d.h (f q) q.2 v v - (d.lapseValue (graphMap f q))^2 * (slope E f q v)^2 := by
  rw [inducedField_apply,h.slice_derivative q v,d.metric_apply]
  change -(d.lapseValue (graphMap f q))^2 * slope E f q v * slope E f q v +
    d.h (f q) q.2 v v = _
  ring

theorem spatial_bound (hs : Spacelike d f) (q : J × M) :
    let u := spatialGradient d f q
    d.h (f q) q.2 u u < ((d.lapseValue (graphMap f q))^2)⁻¹ := by
  intro u
  have hn := sq_pos_of_pos (d.lapse_pos (graphMap f q))
  by_cases hu : u = 0
  · rw [hu,map_zero]
    exact inv_pos.mpr hn
  have hp := hs q.1 q.2 u hu
  rw [h.slice_metric d q u,← h.spatial_pairing d q] at hp
  have ha := (d.riemannian (f q) (f q).property).positive q.2 u hu
  have hh : 0 < d.h (f q) q.2 u u *
      (1 - (d.lapseValue (graphMap f q))^2 * d.h (f q) q.2 u u) := hp.trans_eq (by
    change d.h (f q) q.2 u u - _ * (d.h (f q) q.2 u u)^2 = _
    ring)
  have he := pos_of_mul_pos_right hh ha.le
  rw [← one_div,lt_div_iff₀ hn,mul_comm]
  exact sub_pos.mp he

end Ordered
end Curvature.Graph.Clock
