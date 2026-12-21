import Curvature.Restart.GraphBounds.Lapse
import Curvature.Geometry.Causal.Basic

/-!
# Comparing future cones in graph coordinates

The causal bound controls the spatial term in the differentiated
clock equation by half the absolute time component. This gives
the same cone in both clocks, also on the null boundary.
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

private theorem half_tilt {n z y t : ℝ} (hn : 0 < n)
    (hy : n^2*y^2 ≤ z/4) (hc : z ≤ n^2*t^2) : |y| ≤ |t|/2 := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [div_pow,sq_abs,sq_abs]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  linarith

private theorem clocks {F r t y : ℝ} (hF : 0 < F) (hr : F*r = t-y)
    (hy : |y| ≤ |t|/2) : (0 < r ↔ 0 < t) ∧ (0 < r → t/2 ≤ F*r) := by
  by_cases ht : 0 < t
  · rw [abs_of_pos ht] at hy
    have hh : t/2 ≤ F*r := by linarith [(abs_le.mp hy).2]
    have hp : 0 < r := pos_of_mul_pos_right ((half_pos ht).trans_le hh) hF.le
    exact ⟨iff_of_true hp ht,fun _ => hh⟩
  · rw [abs_of_nonpos (not_lt.mp ht)] at hy
    have hh : F*r ≤ 0 := by linarith [(abs_le.mp hy).1]
    have hn : ¬0 < r := fun hp => (mul_pos hF hp).not_ge hh
    exact ⟨iff_of_false hn ht,fun hp => (hn hp).elim⟩

private theorem speeds {b n g t r F : ℝ} (hb : 0 < b) (hn : 0 < n)
    (hl : b⁻¹*g ≤ n^2*t^2) (he : n ≤ C) (ht : 0 < t)
    (hU : F ≤ U) (hr : 0 < r) (h : t/2 ≤ F*r) :
    √g ≤ 2*U*C*√b*r := by
  have hh : g ≤ b*(n*t)^2 := by
    rw [mul_pow]
    exact (inv_mul_le_iff₀ hb).mp hl
  have hm : t ≤ 2*U*r := by linarith [mul_le_mul_of_nonneg_right hU hr.le]
  have hc : 0 ≤ C := hn.le.trans he
  refine (Real.sqrt_le_sqrt hh).trans ?_
  rw [Real.sqrt_mul hb.le,Real.sqrt_sq (mul_pos hn ht).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul he hm ht.le hc) (Real.sqrt_nonneg b)).trans_eq ?_
  ring

include h
theorem cone_bounds (q : J × Y) (v : TangentSpace A (graphMap f q))
    (hv : d.metric (graphMap f q) v v ≤ 0) :
    let w : ℝ × TangentSpace S q.2 := v
    let r := mvfderiv A h.ordered.theta (graphMap f q) v
    (0 < r ↔ 0 < w.1) ∧
      (0 < r → w.1 / (2*U) ≤ r ∧ √(g₀ q.2 w.2 w.2) ≤ V₀ a C U * r) := by
  intro w r
  let n := d.lapseValue (graphMap f q)
  let H := d.h (f q) q.2 w.2 w.2
  have hn : 0 < n := d.lapse_pos _
  have hc : H ≤ n^2*w.1^2 := by
    rw [d.metric_apply] at hv
    change -(n^2) * w.1 * w.1 + H ≤ 0 at hv
    linarith
  have hs : n^2*(slope X f q w.2)^2 ≤ H/4 :=
    (h.small q w.2).trans (div_le_div_of_nonneg_right
      (h.induced_comparison q w.2).2 (by norm_num))
  have hh := clocks (h.ordered.positive q) (h.dtheta q v) (half_tilt hn hs hc)
  refine ⟨hh.1,fun hr => ⟨?_,?_⟩⟩
  · rw [div_le_iff₀ (mul_pos (by norm_num) h.upper_pos)]
    linarith [hh.2 hr,mul_le_mul_of_nonneg_right (h.speed q).2 hr.le]
  · have hm := (h.comparison (f q) q.2 w.2).1
    rw [Real.exp_neg] at hm
    exact speeds (b₀_pos ..) hn (hm.trans hc) (h.lapse _).2 (hh.1.mp hr)
      (h.speed q).2 hr (hh.2 hr)

theorem directed (q : J × Y) (v : TangentSpace A (graphMap f q)) :
    d.metric (graphMap f q) (normal A d.metric h.ordered.theta (graphMap f q)) v < 0 ↔
      0 < mvfderiv A h.ordered.theta (graphMap f q) v := by
  have hp : 0 < Curvature.lapse A d.metric h.ordered.theta (graphMap f q) :=
    (div_pos h.lower (zero_lt_one.trans_le h.one)).trans_le (h.lapse_lower q)
  rw [normal,map_smul,smul_apply,smul_eq_mul,d.smooth.gradient_pairing,neg_mul,neg_lt_zero]
  exact mul_pos_iff_of_pos_left hp

theorem future_iff (q : J × Y) (v : TangentSpace A (graphMap f q)) :
    Causal.Future A d.metric (normal A d.metric h.ordered.theta) (graphMap f q) v ↔
      Causal.Future A d.metric d.T (graphMap f q) v := by
  have he : d.metric (graphMap f q) (d.T (graphMap f q)) v < 0 ↔ 0 < (v : ℝ × X).1 := by
    have hn := d.lapse_pos (graphMap f q)
    rw [Data.T,map_smul,smul_apply,smul_eq_mul,d.metric_apply]
    change _ * (-_ ^ 2 * 1 * (v : ℝ × X).1 + d.h (f q) q.2 0 (v : ℝ × X).2) < 0 ↔ _
    rw [map_zero,zero_apply,add_zero,mul_one,neg_mul,mul_neg,neg_lt_zero,mul_pos_iff_of_pos_left
      (inv_pos.mpr hn)]
    exact mul_pos_iff_of_pos_left (sq_pos_of_pos hn)
  constructor
  · exact fun hv => ⟨hv.nonzero,hv.causal,he.mpr
      ((h.cone_bounds q v hv.causal).1.mp ((h.directed q v).mp hv.directed))⟩
  · exact fun hv => ⟨hv.nonzero,hv.causal,(h.directed q v).mpr
      ((h.cone_bounds q v hv.causal).1.mpr (he.mp hv.directed))⟩

theorem causal_speed (q : J × Y) (v : TangentSpace A (graphMap f q))
    (hv : Causal.Future A d.metric (normal A d.metric h.ordered.theta) (graphMap f q) v) :
    let w : ℝ × TangentSpace S q.2 := v
    let r := mvfderiv A h.ordered.theta (graphMap f q) v
    0 < w.1 / (2*U) ∧ w.1 / (2*U) ≤ r ∧ √(g₀ q.2 w.2 w.2) ≤ V₀ a C U * r := by
  have hh := h.cone_bounds q v hv.causal
  have he := (h.directed q v).mp hv.directed
  exact ⟨div_pos (hh.1.mp he) (mul_pos (by norm_num) h.upper_pos),hh.2 he⟩

end Curvature.Restart.GraphProduct
