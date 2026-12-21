import Curvature.Bel.Boundary.Basic
import Curvature.Einstein.CanonicalWave.Slice
import Curvature.Einstein.Spacetime
import Curvature.Geometry.RicciCoordinates.Metric

/-!
# Changing the chart on the hypersurface

For `st:bel:boundary` the transverse column is unchanged in the
overlap. Extend the three-dimensional transition differential by
the identity on the first coordinate, preserving its determinant.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Bel.Boundary

open BoundaryAlgebra
open Sobolev (axis)
open Einstein (spacetime point spacePart)
open Einstein.CanonicalData (sliceIn spatialOut)

namespace Transition

private def lift (D : E →L[ℝ] E) : Einstein.X →ₗ[ℝ] Einstein.X :=
  spacetime.toLinearEquiv.toLinearMap.comp
    (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap D.toLinearMap).comp spacetime.symm.toLinearEquiv.toLinearMap)

private theorem det_lift (D : E →L[ℝ] E) : (lift D).det = D.det := by
  have he := LinearMap.det_conj ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap D.toLinearMap)
    spacetime.toLinearEquiv
  rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul] at he
  exact he

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private def extended (v : V) (A : E →ₗ[ℝ] V) : Einstein.X →ₗ[ℝ] V :=
  (EuclideanSpace.proj (0:Fin 4) : Einstein.X →L[ℝ] ℝ).toLinearMap.smulRight v +
    A.comp spatialOut.toLinearMap

private theorem extended_apply (v : V) (A : E →ₗ[ℝ] V) (x : Einstein.X) :
    extended v A x = x 0 • v + A (spacePart x) := rfl

private theorem extended_comp (v : V) (A : E →ₗ[ℝ] V) (D : E →L[ℝ] E) :
    extended v (A.comp D.toLinearMap) = (extended v A).comp (lift D) := by
  ext1 x
  have hh : lift D x = point (x 0) (D (spacePart x)) := rfl
  rw [LinearMap.comp_apply,hh,extended_apply,extended_apply,
    Einstein.point_time,Einstein.spacePart_point]
  rfl

private theorem extended_basis (v : V) (A : E →ₗ[ℝ] V) (i : Slot) :
    extended v A (RicciCoordinates.basis 4 i) =
      Fin.cons (α := fun _ => V) v (fun j => A (axis j)) i := by
  rw [RicciCoordinates.basis_apply]
  cases i using Fin.cases with
  | zero =>
    change extended v A (axis 0) = v
    rw [← Einstein.spacetime_time,Einstein.spacetime_apply,extended_apply]
    simp
  | succ i =>
    change extended v A (axis i.succ) = _
    rw [← Einstein.CanonicalData.sliceIn_axis i,Einstein.CanonicalData.sliceIn_apply,extended_apply]
    simp

private theorem weight_matrix (L : V ≃ₗ[ℝ] Dual ℝ V) (v : V) (A : E →ₗ[ℝ] V) :
    weight L v (fun j => A (axis j)) = Real.sqrt
      |(LinearMap.BilinForm.toMatrix (RicciCoordinates.basis 4)
        (LinearMap.BilinForm.comp L.toLinearMap (extended v A) (extended v A))).det| := by
  unfold weight
  dsimp only
  refine congrArg (fun M : Matrix Slot Slot ℝ => Real.sqrt |M.det|) ?_
  ext i j
  rw [Matrix.of_apply,LinearMap.BilinForm.toMatrix_apply]
  change _ = L (extended v A _) (extended v A _)
  rw [extended_basis,extended_basis]

theorem weight_change (L : V ≃ₗ[ℝ] Dual ℝ V) (v : V) (A : E →ₗ[ℝ] V) (D : E →L[ℝ] E) :
    weight L v (fun i => A (D (axis i))) =
      weight L v (fun i => A (axis i)) * |D.det| := by
  change weight L v (fun i => (A.comp D.toLinearMap) (axis i)) = _
  rw [weight_matrix,weight_matrix,extended_comp]
  let Q := LinearMap.BilinForm.comp L.toLinearMap (extended v A) (extended v A)
  change Real.sqrt |(LinearMap.BilinForm.toMatrix (RicciCoordinates.basis 4)
    (LinearMap.BilinForm.comp Q (lift D) (lift D))).det| = _
  rw [LinearMap.BilinForm.toMatrix_comp (RicciCoordinates.basis 4) (RicciCoordinates.basis 4),Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,LinearMap.det_toMatrix,det_lift]
  rw [show ∀ x y : ℝ, x * y * x = y * x^2 from fun x y => by ring,
    abs_mul,abs_of_nonneg (sq_nonneg D.det),Real.sqrt_mul (abs_nonneg _),Real.sqrt_sq_eq_abs]

end Transition

variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}
    [FiniteDimensional ℝ F] [IsManifold J 1 N] {W : Along J j}

theorem Surface.transition (h : Surface I J g j W) (V : Along J j)
    (A B : MetricCoordinates I M) {x : E} (hp : A.toFun x ∈ B.target) :
    h.density A V x =
      h.density B V (B.invFun (A.toFun x)) * |(A.transitionD B x).det| := by
  suffices hh : ∀ p ∈ B.target, ∀ D : E →L[ℝ] TangentSpace I p,
      weight (h.lorentz.toSmoothMetric.flat (j p)) (V p)
        (fun i => mfderiv I J j p (D (axis i))) =
      h.density B V (B.invFun p) * |((B.coordD p).comp D).det| from hh _ hp (A.paramD x)
  intro p hB D
  obtain ⟨y,hy,rfl⟩ := B.toPartialEquiv.surjOn hB
  rw [B.left_inv' hy]
  have hw := Transition.weight_change (h.lorentz.toSmoothMetric.flat (j (B.toFun y)))
    (V (B.toFun y)) (column J j B y).toLinearMap ((B.coordD (B.toFun y)).comp D)
  refine Eq.trans ?_ hw
  refine congrArg (weight _ _) (funext fun i => ?_)
  change mfderiv I J j _ (D (axis i)) =
    mfderiv I J j _ (B.paramD y (B.coordD _ (D (axis i))))
  rw [B.paramD_coordD hy]

end Curvature.Bel.Boundary
