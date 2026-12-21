import Curvature.Restart.GraphProduct.Basic

/-!
# Metric and spatial covectors of a graph

The directional and raised-index formulations of the small-slope
condition in `st:fd205-2:graph-product` agree. In particular the
form used for raising the slope is the induced metric.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart
open Harmonic (X)
open NormalFoliation (Data)
open Graph
open Graph.Clock (speed slope graphMap Ordered Spacelike spatialGradient)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}

namespace GraphProduct

variable {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

include h

theorem slice_smooth (s : J) : ContMDiff S A ∞ (fun x => (f (s,x),x)) :=
  h.ordered.graph_smooth.comp (NormalFoliation.leaf_smooth s)

theorem riemannian (s : J) : IsRiemannian S (γ d f s) := by
  refine ⟨smooth_inducedField d.smooth ((h.slice_smooth s).mdifferentiable (by simp))
    (chartExtensions_of_smooth (h.slice_smooth s)) ?_,h.spacelike s⟩
  intro x v w he
  by_contra hvw
  have hp := h.spacelike s x (v-w) (sub_ne_zero.mpr hvw)
  rw [map_sub (inducedField S A _ _ x),he,sub_self,zero_apply] at hp
  exact lt_irrefl _ hp

omit h in
def raised (d : Data (E := X) I Y) (f : J × Y → I) (q : J × Y) :=
  gradient S (γ d f q.1) (fun y => Clock.height f (q.1,y)) q.2

theorem pairing (q : J × Y) (v : TangentSpace S q.2) :
    γ d f q.1 q.2 (raised d f q) v = Clock.slope X f q v := by
  rw [raised,(h.riemannian q.1).toSmoothMetric.gradient_pairing]
  have hh := mfderiv_comp_apply q.2 (h.ordered.height_smooth.mdifferentiable (by simp) q)
    ((NormalFoliation.leaf_smooth (E := X) q.1).mdifferentiable (by simp) q.2) v
  rw [NormalFoliation.leaf_deriv] at hh
  exact hh

theorem small_dual (q : J × Y) :
    let w := raised d f q
    d.lapseValue (graphMap f q) * √(γ d f q.1 q.2 w w) ≤ 1/2 := by
  intro w
  have hv : 0 ≤ γ d f q.1 q.2 w w := by
    rcases eq_or_ne w 0 with hz|hz
    · rw [hz,map_zero]
    exact (h.spacelike q.1 q.2 w hz).le
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,Real.sq_sqrt hv]
  rcases hv.eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    norm_num
  have hh := h.small q w
  rw [← h.pairing] at hh
  apply (mul_le_mul_iff_left₀ hz).mp
  unfold w at *
  linarith

theorem dtheta (q : J × Y) (v : TangentSpace A (graphMap f q)) :
    let w : ℝ × TangentSpace S q.2 := v
    Clock.speed X f q * mvfderiv A h.ordered.theta (graphMap f q) v =
      w.1 - Clock.slope X f q w.2 := by
  intro w
  let z : TangentSpace A (graphMap f q) := (0,w.2)
  have he : v = w.1 • Data.timeField X (graphMap f q) + z :=
    NormalFoliation.split (v : ℝ × X)
  have hh := h.ordered.positive q
  rw [he,map_add,map_smul,smul_eq_mul,h.ordered.theta_time,h.ordered.theta_space]
  field_simp
  ring

end GraphProduct
end Curvature.Restart
