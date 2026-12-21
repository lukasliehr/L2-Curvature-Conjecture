import Curvature.Restart.GraphProduct.Fibre

/-!
# The graph product with bounds

The directional test in `st:fd205-2:graph-product` is precisely
the bound on the covector norm. The gradient here is raised with
the positive induced metric in the labels.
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
    [IsManifold S ∞ Y] 
    {J I : Opens ℝ}

namespace GraphProduct

omit [IsManifold S ∞ Y] in
private theorem nonneg {g : BilinearField S Y} (hg : IsRiemannian S g)
    {x : Y} (v : TangentSpace S x) : 0 ≤ g x v v := by
  rcases eq_or_ne v 0 with h|h
  · rw [h,map_zero]
  exact (hg.positive x v h).le

omit [IsManifold S ∞ Y] in
theorem schwarz {g : BilinearField S Y} (hg : IsRiemannian S g)
    {x : Y} (v w : TangentSpace S x) :
    g x v w ^ 2 ≤ g x v v * g x w w := by
  by_cases hv : v = 0
  · simp [hv]
  have h := nonneg hg (g x v v • w - g x v w • v)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hg.symm x w v] at h
  apply (mul_le_mul_iff_right₀ (hg.positive x v hv)).mp
  linarith

theorem dual_iff {d : Data (E := X) I Y} {f : J × Y → I}
    (ho : Ordered X f) (q : J × Y) (hg : IsRiemannian S (γ d f q.1)) :
    let w := raised d f q
    (d.lapseValue (graphMap f q) * √(γ d f q.1 q.2 w w) ≤ 1/2) ↔
      ∀ v : TangentSpace S q.2,
        d.lapseValue (graphMap f q)^2 * Clock.slope X f q v ^ 2 ≤ γ d f q.1 q.2 v v / 4 := by
  intro w
  have he (v : TangentSpace S q.2) : γ d f q.1 q.2 w v = Clock.slope X f q v := by
    unfold w raised
    rw [hg.toSmoothMetric.gradient_pairing]
    have hh := mfderiv_comp_apply q.2 (ho.height_smooth.mdifferentiable (by simp) q)
      ((NormalFoliation.leaf_smooth (E := X) q.1).mdifferentiable (by simp) q.2) v
    rw [NormalFoliation.leaf_deriv] at hh
    exact hh
  have hw := nonneg hg w
  constructor
  · intro hn v
    have hh := pow_le_pow_left₀ (mul_nonneg (d.lapse_pos _).le (Real.sqrt_nonneg _)) hn 2
    rw [mul_pow,Real.sq_sqrt hw] at hh
    rw [← he]
    refine (mul_le_mul_of_nonneg_left (schwarz hg w v) (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hh (nonneg hg v)).trans_eq (by ring)
  · intro hn
    have hh := hn w
    rw [← he] at hh
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt hw]
    rcases hw.eq_or_lt with hz|hz
    · rw [← hz,mul_zero]
      norm_num
    apply (mul_le_mul_iff_left₀ hz).mp
    linarith

end GraphProduct
end Curvature.Restart
