import Curvature.Optical.ParallelFrame.Coordinate.Growth
import Curvature.Optical.ParallelFrame.Coordinate.Vector

/-!
# Derivatives of the initial frame scalar entries

For condition (P4) of `st:fd096-1:frame-coordinate` the derivative
of the scalar pairing is a sum of two covariant pairings. Their
pointwise estimates use the same label function as the Christoffel
comparison and the given initial frame gradient.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical

open Sharp (X time slab xt)
open Sharp.Frame (basis frameGradient)
open ParallelFrame (gammaCost basis_axis)
open Sobolev (axis)

namespace ParallelFrame

def scalarCost (Λ : ℝ) := 2 * (√Λ * (2 * gammaCost Λ) + Λ)

theorem scalarCost_pos {Λ : ℝ} (h : 1 ≤ Λ) : 0 < scalarCost Λ := by
  have := gammaCost_pos h
  unfold scalarCost
  positivity

end ParallelFrame

namespace BroadFace

open ParallelFrame (scalarCost)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X} {t : ℝ}

local notation "D" => ClosedData.cylinder 0 s X

theorem frame_direction_sq (hz : z ∈ D) (k j : Fin 2) :
    let v := frameGradient (H.P z.1) (H.frame z.1) z.2 (axis k) j
    (H.P z.1).g z.2 v v ≤ (√Λ * H.frameDerivative z)^2 := by
  intro v
  let L := H.framed hz.1
  have he : (H.P z.1).g z.2 v v = ∑ i, (L.omega z.2 (axis k) i j)^2 := by
    simp only [L.omega_coord]
    exact (H.evolution.orthogonal hz.1 z.2).squared v
  rw [he]
  refine le_trans ?_ (L.omega_axis z.2 k)
  exact Finset.sum_le_sum fun _ _ =>
    Finset.single_le_sum (f := fun m => (L.omega z.2 (axis k) _ m)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem metric_frame (hz : z ∈ D) (v : X) (j : Fin 2) :
    |(H.P z.1).g z.2 v (H.frame z.1 z.2 j)| ≤ √Λ * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (zero_le_one.trans H.one_le)]
  have he : (H.P z.1).g z.2 (H.frame z.1 z.2 j) (H.frame z.1 z.2 j) = 1 :=
    (H.evolution.ortho _ hz.1 _ _ _).trans (if_pos rfl)
  have hc := (H.evolution.orthogonal hz.1 z.2).cauchy v (H.frame z.1 z.2 j)
  simp only [ContinuousLinearMap.toBilinForm_apply,he,mul_one] at hc
  exact hc.trans ((H.P z.1).bounds z.2 v).2

theorem metric_frame_gradient (hz : z ∈ D) (i j k : Fin 2) :
    |(H.P z.1).g z.2 (axis i) (frameGradient (H.P z.1) (H.frame z.1) z.2 (axis k) j)| ≤
      Λ * H.frameDerivative z := by
  have hΛ := H.one_le
  have hn : 0 ≤ H.frameDerivative z := Real.sqrt_nonneg _
  let v := frameGradient (H.P z.1) (H.frame z.1) z.2 (axis k) j
  have ho := H.evolution.orthogonal hz.1 z.2
  have hv : 0 ≤ (H.P z.1).g z.2 v v :=
    (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hΛ)) (sq_nonneg _)).trans
      ((H.P z.1).bounds z.2 v).1
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  refine (ho.cauchy (axis i) v).trans ((mul_le_mul (ParallelFrame.axis_length ho i).2
    (H.frame_direction_sq hz k j) hv (zero_le_one.trans hΛ)).trans_eq ?_)
  rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hΛ)]
  ring

theorem scalar_derivative (ht : t ∈ Icc 0 s) (x v : X) (i j : Fin 2) :
    fderiv ℝ (fun y => (H.P t).g y (basis i) (H.frame t y j)) x v =
      (H.P t).g x (Curvature.Chart.christoffel (H.P t).g x v (basis i)) (H.frame t x j) +
      (H.P t).g x (basis i) (frameGradient (H.P t) (H.frame t) x v j) := by
  have hg := ((H.P t).smooth.differentiable (by simp) x).hasFDerivAt
  have hv := ((H.framed ht).smooth j).differentiable (by simp) x
  have hd := (hg.clm_apply (hasFDerivAt_const (basis i) x)).clm_apply hv.hasFDerivAt
  have hh := DFunLike.congr_fun hd.fderiv v
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,zero_apply,
    map_zero,zero_add,(H.P t).chart.compatible (mem_univ x)] at hh
  rw [frameGradient,map_add,add_left_comm]
  exact hh

theorem initialScalar_le (x : X) (i j : Fin 2) :
    ‖fderiv ℝ (fun y => (H.P 0).g y (basis i) (H.frame 0 y j)) x‖ ≤
      scalarCost Λ * H.coordinateMajorant x := by
  have hΛ := H.one_le
  have hp := H.coordMajorant_nonneg x
  have hg := ParallelFrame.gammaCost_pos hΛ
  have hz := H.initial x
  let f (y : X) := (H.P 0).g y (basis i) (H.frame 0 y j)
  let d : X := WithLp.toLp 2 fun k => fderiv ℝ f x (axis k)
  have he : ‖fderiv ℝ f x‖ = ‖d‖ := by
    rw [Optical.fderiv_euclidean_norm]
    exact (congrArg Real.sqrt (EuclideanSpace.real_norm_sq_eq d).symm).trans
      (Real.sqrt_sq (norm_nonneg d))
  change ‖fderiv ℝ f x‖ ≤ _
  rw [he,scalarCost,mul_assoc]
  refine ParallelFrame.norm_two_le (by positivity) fun k => ?_
  change ‖fderiv ℝ (fun y => (H.P 0).g y (basis i) (H.frame 0 y j)) x (axis k)‖ ≤ _
  rw [Real.norm_eq_abs,H.scalar_derivative hz.1,basis_axis,add_mul,mul_assoc,mul_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (H.metric_frame hz _ _).trans (mul_le_mul_of_nonneg_left
      ((H.gamma_norm _ _ _).trans (mul_le_mul_of_nonneg_left
        (H.connectionArray_bound hz) (by norm_num))) (Real.sqrt_nonneg _))
  exact (H.metric_frame_gradient hz i j k).trans
    (mul_le_mul_of_nonneg_left (H.initialDerivative_le x) (zero_le_one.trans hΛ))

end BroadFace
end Curvature.Optical
