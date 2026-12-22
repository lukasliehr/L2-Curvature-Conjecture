import Curvature.Optical.ParallelFrame.Coordinate
import Curvature.Optical.ParallelFrame.Covariant

/-!
# Cartesian spatial derivatives of the parallel frame

For `st:alignment:broad-frame:bounds` subtract the Christoffel
correction from each covariant derivative and measure all eight
entries of the resulting coordinate derivative in the square sum.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical

open Sharp (X time slab xt)
open Sharp.Frame (basis)
open Sobolev (axis)
open Heat.Plane (Mat)

namespace ParallelFrame

def columnMatrix : (Fin 2 → X) →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => Matrix.of fun i j => basis.dualBasis i (v j)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

theorem columnMatrix_apply (v : Fin 2 → X) (i j : Fin 2) : columnMatrix v i j = v j i := by
  change basis.dualBasis i (v j) = _
  rw [Basis.dualBasis_apply]
  simp [basis]

def spatialCost (K₀ Λ : ℝ) :=
  4*Λ * covariantCost K₀ Λ + 16*√Λ * fieldCost K₀ Λ

theorem spatialCost_pos {K₀ Λ : ℝ} (hK : 1 ≤ K₀) (hΛ : 1 ≤ Λ) : 0 < spatialCost K₀ Λ := by
  have := covariantCost_pos hK hΛ
  have := fieldCost_pos hK hΛ
  unfold spatialCost
  positivity

end ParallelFrame

namespace BroadFace

open ParallelFrame (Array₃ columnMatrix spatialCost covariantCost fieldCost)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}

local notation "D" => ClosedData.cylinder 0 s X

def frameSpatial (z : ℝ × X) : Array₃ :=
  WithLp.toLp 2 fun i => fderiv ℝ (fun y => H.frameMatrix (z.1,y)) z.2 (axis i)

theorem frameSpatial_apply (hz : z ∈ D) (i k j : Fin 2) :
    H.frameSpatial z i k j = fderiv ℝ (fun y => H.frame z.1 y j) z.2 (axis i) k := by
  let d (j : Fin 2) := fderiv ℝ (fun y => H.frame z.1 y j) z.2
  have hd : HasFDerivAt (fun y => fun j => H.frame z.1 y j)
      (ContinuousLinearMap.pi d) z.2 :=
    hasFDerivAt_pi.mpr fun j => (((H.framed hz.1).smooth j).differentiable (by simp) _).hasFDerivAt
  have he : (fun y => H.frameMatrix (z.1,y)) = columnMatrix ∘ (fun y => fun j => H.frame z.1 y j) := rfl
  change fderiv ℝ (fun y => H.frameMatrix (z.1,y)) z.2 (axis i) k j = _
  erw [he,(columnMatrix.hasFDerivAt.comp z.2 hd).fderiv,ContinuousLinearMap.comp_apply,
    ParallelFrame.columnMatrix_apply]
  rfl

theorem spatial_column (hz : z ∈ D) (i j : Fin 2) :
    ‖fderiv ℝ (fun y => H.frame z.1 y j) z.2 (axis i)‖ ≤
      Λ * H.frameDerivative z + 4*√Λ * ‖H.connectionArray z‖ := by
  let v := Sharp.Frame.frameGradient (H.P z.1) (H.frame z.1) z.2 (axis i) j
  have hΛ := H.one_le
  have hn : 0 ≤ H.frameDerivative z := Real.sqrt_nonneg _
  have hv : ‖v‖ ≤ Λ * H.frameDerivative z := by
    apply le_of_sq_le_sq _ (by positivity)
    have h := (inv_mul_le_iff₀ (H.P z.1).pos).mp
      (((H.P z.1).bounds z.2 v).1.trans (H.frame_direction_sq hz i j))
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hΛ)] at h
    exact h.trans_eq (by ring)
  have he : fderiv ℝ (fun y => H.frame z.1 y j) z.2 (axis i) = v -
      Curvature.Chart.christoffel (H.P z.1).g z.2 (H.frame z.1 z.2 j) (axis i) := by
    unfold v Sharp.Frame.frameGradient
    rw [(H.P z.1).chart.christoffel_symm (mem_univ _) (axis i),add_sub_cancel_right]
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hv (H.gamma_frame_le hz i j))

theorem frameSpatial_le (hz : z ∈ D) :
    ‖H.frameSpatial z‖ ≤ 4*Λ * H.frameDerivative z + 16*√Λ * ‖H.connectionArray z‖ := by
  have hΛ := H.one_le
  have hn : 0 ≤ H.frameDerivative z := Real.sqrt_nonneg _
  refine (ParallelFrame.triple_le (F := H.frameSpatial z)
    (by positivity : 0 ≤ Λ * H.frameDerivative z + 4*√Λ * ‖H.connectionArray z‖)
    (fun i k j => ?_)).trans_eq (by ring)
  rw [H.frameSpatial_apply hz]
  exact (PiLp.norm_apply_le _ k).trans (H.spatial_column hz i j)

theorem connectionArray_continuous : ContinuousOn H.connectionArray D := by
  let f (z : ℝ × X) (i : Fin 2) : Mat :=
    Matrix.of fun k j => SectionCurl.Commutator.Γ H.γ z (axis i) (axis j) k
  have hf (i) : ContinuousOn (fun z => f z i) D := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_matrix fun k j => ?_
    have h := H.transport.commutator_metric.Γ_smooth.continuousOn
    exact ((EuclideanSpace.proj k : X →L[ℝ] ℝ).continuous.comp
      ((h.restrict.clm_apply (continuous_const (y := axis i))).clm_apply
        (continuous_const (y := axis j))))
  refine ((PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.mpr hf)).congr fun z hz => ?_
  exact PiLp.ext fun i => Matrix.ext fun k j => H.connectionArray_on hz i k j

end BroadFace
end Curvature.Optical
