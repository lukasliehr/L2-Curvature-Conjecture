import Curvature.Dispersive.Rays.Fields
import Curvature.Optical.Alignment.Data

/-!
# Components of screen tensors in the parallel frame

The parallel frame of a face, pushed forward by the chart, is an orthonormal frame of the screen.
The entries of a covariant field of the slab in the planar setting are its values on this frame.
For a screen tensor the pointwise length is therefore the metric length of the screen.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical.AngularGeometry
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (ScreenFrame)
open Parabolic (spatialDeriv)
open Sharp.Frame (Basis₂ Word words)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

section Components
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

theorem tensor_component (e : Basis₂) (M : MultilinearMap ℝ (fun _ : Fin k => R₂) ℝ)
    (I : Fin 0 → Fin 2) (J : Fin k → Fin 2) :
    Tensor.components e 0 k ((Tensor.covariantEquiv R₂ k).symm M) (I,J) = M (e ∘ J) := by
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,LinearEquiv.apply_symm_apply]

/-- The tensor on the plane whose coordinate components are the values of a covariant tensor along
a linear map has the values on the images of any basis as its components in that basis. -/
theorem components_along (F : V [×k]→L[ℝ] ℝ) (A : R₂ →L[ℝ] V) (e : Basis₂) (w : Word (0+k)) :
    Sharp.Frame.components e 0 k ((Tensor.components Sharp.Frame.basis 0 k).symm fun ij =>
      F fun a => A (Sharp.Frame.basis (ij.2 a))) w =
        F fun a => A (e (((words 0 k).symm w).2 a)) := by
  have h : (Tensor.components Sharp.Frame.basis 0 k).symm
      (fun ij => F fun a => A (Sharp.Frame.basis (ij.2 a))) = (Tensor.covariantEquiv R₂ k).symm
        (F.compContinuousLinearMap fun _ => A).toMultilinearMap := by
    rw [LinearEquiv.symm_apply_eq]
    funext ⟨I,J⟩
    exact (tensor_component Sharp.Frame.basis
      (F.compContinuousLinearMap fun _ => A).toMultilinearMap I J).symm
  rw [h,Sharp.Frame.components_apply]
  exact tensor_component e _ _ _

/-- The Euclidean length of the components is the square sum over the images of the basis. -/
theorem norm_along (F : V [×k]→L[ℝ] ℝ) (A : R₂ →L[ℝ] V) (e : Basis₂) :
    ‖Sharp.Frame.components e 0 k ((Tensor.components Sharp.Frame.basis 0 k).symm fun ij =>
      F fun a => A (Sharp.Frame.basis (ij.2 a)))‖ = frameLength (fun i => A (e i)) F := by
  refine (sq_eq_sq₀ (norm_nonneg _) (frameLength_nonneg _ F)).mp ?_
  rw [frameLength_sq,EuclideanSpace.real_norm_sq_eq]
  simp only [components_along]
  rw [← (words 0 k).sum_comp,Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply,Finset.univ_unique,Finset.sum_singleton]
  rfl

end Components

namespace FaceSetting
variable {S : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {C : FaceChart T σ θ} {c K : ℝ}
    (Q : FaceSetting C c K) {k : ℕ} {z : ℝ × R₂}

/-- The parallel orthonormal screen frame of the face, as vectors of the slab. -/
def screen (z : ℝ × R₂) (i : Fin 2) : ℝ × Space := C.push (z.1,(c,z.2)) (Q.A.e z.1 z.2 i)

/-- The differential of the labels of a section, with values in the slab. -/
def lift (C : FaceChart T σ θ) (c : ℝ) (z : ℝ × R₂) : R₂ →L[ℝ] ℝ × Space :=
  (ContinuousLinearMap.inr ℝ ℝ Space).comp
    ((spatialDeriv C.X (z.1,(c,z.2))).comp (ContinuousLinearMap.inr ℝ ℝ R₂))

theorem planeField_eq (F : SlotField k) (z : ℝ × R₂) : C.planeField c F z =
    (Tensor.components Sharp.Frame.basis 0 k).symm fun ij =>
      F (C.face c z) fun a => lift C c z (Sharp.Frame.basis (ij.2 a)) := rfl

/-- The entries of a covariant field in the planar setting are its values on the screen frame. -/
theorem entries_apply (F : SlotField k) (z : ℝ × R₂) (w : Word (0+k)) :
    Q.A.entries (C.planeField c F) z w =
      F (C.face c z) fun a => Q.screen z (((words 0 k).symm w).2 a) :=
  components_along (F (C.face c z)) (lift C c z) (Q.A.e z.1 z.2) w

theorem magnitude_frame (F : SlotField k) (z : ℝ × R₂) :
    Q.A.magnitude (C.planeField c F) z = frameLength (Q.screen z) (F (C.face c z)) :=
  norm_along (F (C.face c z)) (lift C c z) (Q.A.e z.1 z.2)

theorem screen_sum (z : ℝ × R₂) (i : Fin 2) :
    Q.screen z i = ∑ a : Fin 2, (Q.A.e z.1 z.2 i) a • C.tangent (z.1,(c,z.2)) a := by
  have h : lift C c z (∑ a : Fin 2, (EuclideanSpace.basisFun (Fin 2) ℝ).repr (Q.A.e z.1 z.2 i) a •
      EuclideanSpace.basisFun (Fin 2) ℝ a) = lift C c z (Q.A.e z.1 z.2 i) :=
    congrArg _ ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (Q.A.e z.1 z.2 i))
  rw [map_sum] at h
  exact h.symm.trans (Finset.sum_congr rfl fun a _ => map_smul (lift C c z) _ _)

theorem screen_plane (hz : z.1 ∈ Icc 0 S) (i : Fin 2) :
    Q.screen z i ∈ (T.phase σ).plane (C.face c z) θ := by
  rw [Q.screen_sum z i]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (C.tangent_plane hz (c,z.2) a)

/-- The pushed parallel frame is an orthonormal frame of the screen. -/
theorem screen_frame (hz : z.1 ∈ Icc 0 S) :
    ScreenFrame (T.phase σ) (C.face c z) θ (Q.screen z) where
  mem i :=
    have hl := (T.phase σ).laws (p := C.face c z) hz (mem_univ θ)
    ⟨(hl.symm _ _).trans (Q.screen_plane hz i).1,(hl.symm _ _).trans (Q.screen_plane hz i).2⟩
  ortho i j := by
    refine Eq.trans ?_ (Q.A.ortho z.1 hz z.2 i j)
    rw [Q.metric z.1 hz]
    refine (PhaseSlab.metric_slice _ _ _).trans ?_
    change _ * 0 * 0 + _ = _
    rw [mul_zero,zero_add]
    rfl

/-- The pointwise length of a screen tensor on the face is its metric length. -/
theorem magnitude_size (hz : z.1 ∈ Icc 0 S) {F : SlotField k}
    (hF : Optical.AngularGeometry.pull ((T.phase σ).proj (C.face c z) θ) (F (C.face c z)) =
      F (C.face c z)) :
    Q.A.magnitude (C.planeField c F) z = PhaseSlab.size T.slab (C.face c z) (F (C.face c z)) :=
  (Q.magnitude_frame F z).trans
    (Dispersive.Rays.size_screen (Q.screen_frame hz) hz (mem_univ θ) hF).symm

end FaceSetting
end Curvature.Optical.Alignment
