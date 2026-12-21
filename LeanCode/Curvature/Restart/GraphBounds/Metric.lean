import Curvature.Restart.GraphProduct.Basic
import Curvature.Graph.Intrinsic.Geometry.Distance

/-!
# Metric comparison on a graph product

Lemma 134.14. A bound on the action of the spatial slope
controls the loss in the induced quadratic form directly.
The path comparison then applies to spatial metrics at each time.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart.GraphProduct
open Harmonic (X)
open NormalFoliation (Data)
open Graph
open Graph.Clock (speed slope graphMap spatialGradient)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}
    {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

def b₀ (a C : ℝ) := Real.exp (C*a)
def a₀ (a C : ℝ) := 3/(4*b₀ a C)
def V₀ (a C U : ℝ) := 2*U*C*√(b₀ a C)

theorem b₀_pos (a C : ℝ) : 0 < b₀ a C := Real.exp_pos _
theorem a₀_pos (a C : ℝ) : 0 < a₀ a C :=
  div_pos (by norm_num) (mul_pos (by norm_num) (b₀_pos ..))

include h

theorem upper_pos : 0 < U := h.lower.trans_le h.limits

theorem V₀_pos : 0 < V₀ a C U :=
  mul_pos (mul_pos (mul_pos (by norm_num) h.upper_pos) (zero_lt_one.trans_le h.one))
    (Real.sqrt_pos.mpr (b₀_pos ..))

theorem induced_comparison (q : J × Y) (v : TangentSpace S q.2) :
    3/4 * d.h (f q) q.2 v v ≤ γ d f q.1 q.2 v v ∧
    γ d f q.1 q.2 v v ≤ d.h (f q) q.2 v v := by
  have ht := h.slice_metric q v
  have hh := h.small q v
  have hn := mul_nonneg (sq_nonneg (d.lapseValue (graphMap f q))) (sq_nonneg (slope X f q v))
  constructor <;> linarith

theorem metric_bounds (t : J) (x : Y) (v : TangentSpace S x) :
    a₀ a C * g₀ x v v ≤ γ d f t x v v ∧ γ d f t x v v ≤ b₀ a C * g₀ x v v := by
  have he := h.comparison (f (t,x)) x v
  have ht := h.induced_comparison (t,x) v
  have hl := he.1
  rw [Real.exp_neg] at hl
  refine ⟨le_trans ?_ ht.1,ht.2.trans he.2⟩
  have h₀ : a₀ a C = 3/4 * (Real.exp (C*a))⁻¹ := by unfold a₀ b₀; ring
  rw [h₀,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

open Intrinsic.Geometry (distance_bound complete_of_comparison)

theorem metric_lower (t : J) (x : Y) (v : TangentSpace S x) :
    g₀ x v v ≤ (a₀ a C)⁻¹ * γ d f t x v v :=
  (le_inv_mul_iff₀ (a₀_pos a C)).mpr (h.metric_bounds t x v).1

theorem complete_graph (t : J) (hg : IsRiemannian S (γ d f t)) :
    hg.LengthComplete :=
  complete_of_comparison h.metric hg (inv_pos.mpr (a₀_pos ..)) (h.metric_lower t) h.complete

theorem distance_bounds (t : J) (hg : IsRiemannian S (γ d f t)) (x y : Y) :
    ENNReal.ofReal (√(a₀ a C)) * h.metric.edist x y ≤ hg.edist x y ∧
    hg.edist x y ≤ ENNReal.ofReal (√(b₀ a C)) * h.metric.edist x y := by
  refine ⟨?_,distance_bound hg h.metric (b₀_pos ..) (fun u v => (h.metric_bounds t u v).2) x y⟩
  have ht := distance_bound h.metric hg (inv_pos.mpr (a₀_pos ..)) (h.metric_lower t) x y
  have hp := Real.sqrt_pos.mpr (a₀_pos a C)
  rw [Real.sqrt_inv,ENNReal.ofReal_inv_of_pos hp] at ht
  rw [mul_comm,← div_eq_mul_inv] at ht
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hp).ne')
    (.inl ENNReal.ofReal_ne_top)).mp ht

end Curvature.Restart.GraphProduct
