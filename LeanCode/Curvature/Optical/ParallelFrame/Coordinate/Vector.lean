import Curvature.Optical.ParallelFrame.Coordinate.Matrices
import Curvature.Optical.ParallelFrame.Covariant.Remainder

/-!
# Norms of the coordinate vectors and their derivatives

For `st:fd096-1:frame-coordinate` the spatial derivative is the
Christoffel operator evaluated on a constant vector. The time
derivative has the null form as its metric pairing. Every norm
here uses the prescribed metric on its free indices.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical

open Sharp (X time slab xt)
open Sharp.Frame (basis SlabField spatial spatialGradient)
open Sharp.Frame.SlabField (coordinate)
open Sharp.Frame.Spatial (array spatial_array)
open Sobolev (axis)

namespace ParallelFrame

theorem basis_axis (i : Fin 2) : basis i = axis i := by simp [basis,axis]

theorem spatial_coordinate {Λ : ℝ} (P : Heat.Plane.Comparable Λ) (t : ℝ) (i : Fin 2)
    (x v : X) :
    spatial P (fun y => coordinate i (t,y)) x v =
      (Tensor.vectorEquiv X).symm (Chart.christoffel P.g x v (axis i)) := by
  apply (Tensor.components basis _ _).injective
  funext ij
  obtain ⟨I,J⟩ := ij
  change array basis (spatial P _ _ _) I J = _
  rw [spatial_array,Tensor.covar_apply,Finset.univ_eq_empty (α := Fin 0),Finset.sum_empty,
    sub_zero,Fin.sum_univ_one,Tensor.vector_components]
  simp only [Sharp.Frame.Spatial.directional,Sharp.Frame.Spatial.gamma,array,Matrix.of_apply,
    coordinate,Sharp.Frame.SlabField.vector,Tensor.vector_components,Function.update_self,
    fderiv_const_apply,zero_apply,zero_add,Tensor.frameMatrix_apply]
  simpa only [basis_axis i] using! Tensor.evaluation_sum basis
    ((basis.dualBasis (I 0)).comp (Chart.christoffel P.g x v).toLinearMap) (basis i)

end ParallelFrame

namespace BroadFace

open ParallelFrame (basis_axis spatial_coordinate)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}

local notation "D" => ClosedData.cylinder 0 s X

theorem vector_sq (F : SlabField 1 0) (z : ℝ × X) :
    H.length F z ^ 2 = (H.P z.1).g z.2
      (Tensor.vectorEquiv X (F z)) (Tensor.vectorEquiv X (F z)) := by
  have hh := Bochner.tensorNorm_sq (p := z.2) (H.P z.1).riemannian (F z)
  rw [Tensor.metricPair_vector_tensor] at hh
  exact hh

theorem coordinate_le (hz : z ∈ D) (i : Fin 2) :
    H.length (coordinate i) z ≤ √Λ := by
  apply Real.le_sqrt_of_sq_le
  rw [H.vector_sq,coordinate,Sharp.Frame.SlabField.vector,LinearEquiv.apply_symm_apply,basis_axis]
  exact (ParallelFrame.axis_length (H.evolution.orthogonal hz.1 z.2) i).2

theorem coordTime_le (hz : z ∈ D) (i : Fin 2) :
    H.coordTime i z ≤ 2*√Λ*Λ*H.length H.χ z := by
  have ho := H.evolution.orthogonal hz.1 z.2
  have hΛ := H.one_le
  have hk := H.length_nonneg H.χ z
  have hn := H.transport.n_pos (H.on_face hz)
  have he (j) :
      |(H.frame z.1 z.2).repr (H.A z (axis i)) j| ≤ √Λ * (Λ * H.length H.χ z) := by
    rw [← ho.coord,ContinuousLinearMap.toBilinForm_apply,H.A_apply hz]
    have hh := H.K_axis hz i j
    have hu : H.length H.K z = |H.n z| * H.length H.χ z :=
      ParallelFrame.length_smul ho (H.χ z) (H.n z)
    rw [hu,abs_of_pos hn] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (H.lapse _ hz).2 hk) (Real.sqrt_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [coordTime,H.vector_sq,H.Dt_Z hz,basis_axis]
  refine (ho.squared _).trans_le ?_
  rw [Fin.sum_univ_two]
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) (he 0) 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (he 1) 2
  rw [sq_abs] at h₀ h₁
  linarith only [h₀,h₁,sq_nonneg (√Λ * (Λ * H.length H.χ z))]

theorem gamma_frame_le (hz : z ∈ D) (i a : Fin 2) :
    ‖Curvature.Chart.christoffel (H.P z.1).g z.2 (H.frame z.1 z.2 a) (axis i)‖ ≤
      4 * √Λ * ‖H.connectionArray z‖ := by
  let v := H.frame z.1 z.2 a
  change ‖Curvature.Chart.christoffel (H.P z.1).g z.2 v _‖ ≤ _
  rw [← Sobolev.sum_coord_axis v,map_sum,sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ => √Λ * (2 * ‖H.connectionArray z‖)) fun j _ => ?_).trans_eq ?_)
  · rw [map_smul,smul_apply,norm_smul]
    exact mul_le_mul ((PiLp.norm_apply_le v j).trans (H.frame_norm hz a))
      (H.gamma_norm z j i) (norm_nonneg _) (Real.sqrt_nonneg _)
  · simp
    ring

theorem coordGradient_le (hz : z ∈ D) (i : Fin 2) :
    H.coordGradient i z ≤ 8*Λ*‖H.connectionArray z‖ := by
  let e := H.frame z.1 z.2
  let F := H.gradient (coordinate i) z
  have ho := H.evolution.orthogonal hz.1 z.2
  have hΛ := H.one_le
  have hg (j k : Fin 1 → Fin 2) :
      Tensor.components e 1 1 F (j,k) = e.repr
        (Curvature.Chart.christoffel (H.P z.1).g z.2 (e (k 0)) (axis i)) (j 0) := by
    have hh := Tensor.insert_basis e F (k 0) j (Fin.tail k)
    rw [Fin.cons_self_tail] at hh
    rw [← hh]
    unfold F Chart.gradient
    rw [Sharp.Frame.spatial_insert,spatial_coordinate,Tensor.vector_components,Basis.dualBasis_apply]
  have hx (j k : Fin 1 → Fin 2) : |Tensor.components e 1 1 F (j,k)| ≤
      4*Λ*‖H.connectionArray z‖ := by
    let V := Curvature.Chart.christoffel (H.P z.1).g z.2 (e (k 0)) (axis i)
    rw [hg]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    have hm : (H.P z.1).g z.2 V V = ∑ n, (e.repr V n)^2 := ho.squared V
    have hv : ‖V‖ ≤ _ := H.gamma_frame_le hz i (k 0)
    refine (Finset.single_le_sum (f := fun n => (e.repr V n)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (j 0))).trans (hm.ge.trans (((H.P z.1).bounds z.2 V).2.trans ?_))
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (zero_le_one.trans hΛ)).trans_eq ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt (zero_le_one.trans hΛ)]
    ring
  have he (a b) : (H.P z.1).riemannian.flat z.2 (e a) (e b) =
      if a=b then 1 else 0 := ho a b
  apply le_of_sq_le_sq _ (by positivity)
  refine (Bochner.tensorNorm_sq (p := z.2) (H.P z.1).riemannian F).trans_le ?_
  rw [Tensor.metricPair_ortho he]
  refine (Finset.sum_le_sum (g := fun _ => (4*Λ*‖H.connectionArray z‖)^2)
    fun jk _ => ?_).trans_eq ?_
  · simpa only [sq_abs,← sq] using! pow_le_pow_left₀ (abs_nonneg _) (hx jk.1 jk.2) 2
  · simp [Tensor.Index]
    ring

end BroadFace
end Curvature.Optical
