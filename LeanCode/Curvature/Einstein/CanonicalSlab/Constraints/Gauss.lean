import Curvature.Einstein.CanonicalSlab.Constraints.Slice

/-!
# The coordinate constraints are the signed Gauss–Codazzi contractions

For `st:fm029-7:canonical-slab`, keep the ambient Ricci terms. The
normal has squared length −1 and the second form is minus the normal
derivative paired with a tangent vector. These fix the signs in both
the Hamiltonian and momentum identities.
-/

open Filter MeasureTheory Set Module
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.CanonicalSlab.Initial
open Sobolev (axis)
open ConstraintFields (hamiltonian momentum)

variable {T : ℝ} {h k : ConstraintFields.Field} {g : X → Sym 4} (P : Initial T h k g)
include P

theorem mean_eq : P.surface.mean = ConstraintFields.trace h k := by
  funext x
  rw [P.data.trace_eq (mem_univ x),Hypersurface.Slice.mean,Hypersurface.Slice.shape,P.form_eq]
  rfl

theorem normSq_eq (x : SpatialVector) : P.surface.normSq x = ConstraintFields.normSq h k x := by
  rw [P.surface.normSq_coordinates (RicciCoordinates.basis 3) (mem_univ x),
    ConstraintFields.normSq]
  have h₀ : Chart.gram (P.surface.h x) (RicciCoordinates.basis 3) = h x :=
    RicciCoordinates.gram_form (h x)
  have he (i j) : P.surface.b x (RicciCoordinates.basis 3 i) (RicciCoordinates.basis 3 j) =
      k x i j := by rw [RicciCoordinates.basis_apply,RicciCoordinates.basis_apply]; exact P.second x i j
  simp only [h₀,he]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem derivative_eq (x u v w : SpatialVector) :
    P.surface.db x u v w =
      Chart.formD (RicciCoordinates.field h) (RicciCoordinates.field k) x u v w := by
  have hd := ((RicciCoordinates.field_regular P.data.smooth_second).contDiffAt
    (univ_mem (f := 𝓝 x))).differentiableAt (by simp)
  rw [Hypersurface.Slice.db,P.form_eq,Chart.formD_apply hd,sub_sub]
  rfl

theorem divergence_eq (x : SpatialVector) (j : Fin 3) :
    P.surface.divergence x (axis j) = ConstraintFields.divergence h k j x := by
  rw [P.surface.divergence_coordinates (RicciCoordinates.basis 3) (mem_univ x),
    P.data.divergence_eq (mem_univ x) j]
  have h₀ : Chart.gram (P.surface.h x) (RicciCoordinates.basis 3) = h x :=
    RicciCoordinates.gram_form (h x)
  simp only [P.derivative_eq,h₀,RicciCoordinates.basis_apply]
  rfl

theorem hamiltonian_eq (x : SpatialVector) :
    hamiltonian h k x = Chart.scalarCurvature (metric g) (point 0 x) +
      2 * Chart.ricci (metric g) (point 0 x) (axis 0) (axis 0) := by
  have H := P.surface.signed_scalar (x := x) (mem_univ x)
  rw [P.mean_eq,P.normSq_eq] at H
  change Chart.scalarCurvature (RicciCoordinates.field h) x -
    -1 * (ConstraintFields.trace h k x ^ 2 - ConstraintFields.normSq h k x) =
    Chart.scalarCurvature (metric g) (point 0 x) -
      2 * -1 * Chart.ricci (metric g) (point 0 x) (axis 0) (axis 0) at H
  rw [hamiltonian,P.data.scalar_eq (mem_univ x)]
  linarith only [H]

theorem momentum_eq (x : SpatialVector) (j : Fin 3) :
    momentum h k j x = -Chart.ricci (metric g) (point 0 x) (axis 0) (axis j.succ) := by
  have hx : x ∈ P.surface.U := mem_univ x
  obtain ⟨b,hb⟩ := exists_ortho_frame (B := (P.surface.h x).toBilinForm)
    (P.surface.metric.symm x hx) (P.surface.positive x hx) rfl
  have H := P.surface.momentum hx b hb (axis j)
  rw [P.divergence_eq,P.mean_eq] at H
  change momentum h k j x =
    -1 * Chart.ricci (metric g) (point 0 x) (axis 0) (CanonicalData.sliceIn (axis j)) at H
  rwa [CanonicalData.sliceIn_axis,neg_one_mul] at H

end Curvature.Einstein.CanonicalSlab.Initial
