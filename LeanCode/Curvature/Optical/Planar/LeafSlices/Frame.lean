import Curvature.Sharp.Frame.Spatial.Components
import Curvature.Sharp.Frame.Spatial.Slot

/-!
# The covariant derivative in an arbitrary smooth orthonormal frame

For `st:fm095-1:leaf-slices` only (P1) is available, so the frame of a
leaf may have a derivative of infinite mixed norm. The component formula
is local and the transition calculation of the framed leaves applies
without any bound on the frame.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar.LeafSlices

open Sharp (X)
open Sharp.Frame
open Sharp.Frame.Spatial
open Sobolev (axis)
open Tensor (Entries MatrixJet transition frameMatrix covar act)

variable {K : ℝ} {M : ℝ≥0∞} (L : Leaf K M) {p q : ℕ}

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

private def rotation (x v : X) : M₂ := Matrix.of (L.omega x v)

private theorem frame_jet (x v : X) :
    MatrixJet (fun t => transition (L.e (path x v t)) basis) (transition (L.e x) basis)
      (transition (L.e x) basis * rotation L x v - gamma L.P x v * transition (L.e x) basis) := by
  refine ⟨by rw [path_zero],fun i j => ?_⟩
  let G := Chart.christoffel L.P.g x v
  have h₁ : (transition (L.e x) basis * rotation L x v) i j =
      basis.dualBasis i (frameGradient L.P L.e x v j) := by
    rw [Matrix.mul_apply,← Tensor.evaluation_sum (L.e x)]
    simp only [rotation,Matrix.of_apply,L.omega_coord,Tensor.transition_apply,Basis.dualBasis_apply]
  have h₂ : (gamma L.P x v * transition (L.e x) basis) i j =
      basis.dualBasis i (G (L.e x j)) := by
    rw [Matrix.mul_apply]
    simp only [gamma,Tensor.frameMatrix_apply,Tensor.transition_apply]
    exact Tensor.evaluation_sum basis ((basis.dualBasis i).comp G.toLinearMap) (L.e x j)
  rw [Matrix.sub_apply,h₁,h₂,frameGradient,map_add,add_sub_cancel_right]
  have he := ((L.smooth j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (path_derivative x v)
  rw [path_zero] at he
  exact (basis.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ he

private theorem coframe_jet (x v : X) :
    MatrixJet (fun t => transition basis (L.e (path x v t))) (transition basis (L.e x))
      (transition basis (L.e x) * gamma L.P x v - rotation L x v * transition basis (L.e x)) := by
  let D : M₂ := Matrix.of fun i j => fderiv ℝ (fun y => transition basis (L.e y) i j) x v
  have hB : MatrixJet (fun t => transition basis (L.e (path x v t)))
      (transition basis (L.e x)) D := by
    refine ⟨by rw [path_zero],fun i j => ?_⟩
    have h := ((L.coframe_smooth i j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      (path_derivative x v)
    rw [path_zero] at h
    exact h
  exact inverse_jet hB (frame_jet L x v)
    (fun s => (Tensor.transition_inv basis (L.e (path x v s))).2)
    (Tensor.transition_inv basis (L.e x)).1

private def listD (F : X → Tensor X p q) (x v : X) : Entries (Fin 2) p q :=
  Matrix.of fun I J => fderiv ℝ (L.list F) x v (Fin.append I J)

private theorem moving_jet {F : X → Tensor X p q} (hF : Regular F) (x v : X) :
    MatrixJet (fun t => array (L.e (path x v t)) (F (path x v t))) (array (L.e x) (F x))
      (listD L F x v) := by
  refine ⟨by rw [path_zero],fun I J => ?_⟩
  have hh := (((L.smooth_iff F).mp hF).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (path_derivative x v)
  rw [path_zero] at hh
  let e : ListSpace (p+q) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.append I J)
  refine (e.hasFDerivAt.comp_hasDerivAt _ hh).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun _ => (components_append _ _ _ _ I J).symm

private theorem moving {F : X → Tensor X p q} (hF : Regular F) (x v : X) :
    array (L.e x) (spatial L.P F x v) =
      covar (rotation L x v) (array (L.e x) (F x)) (listD L F x v) := by
  rw [array_transition,spatial_array]
  exact (Tensor.covar_transition (coframe_jet L x v) (frame_jet L x v)
    (fixed_jet hF x v) (moving_jet L hF x v) (Eventually.of_forall fun _ =>
      array_transition _ _)).symm

private theorem correction_append (x v : X) (F : Tensor X p q) (I : Word p) (J : Word q) :
    L.correction x v (components (L.e x) p q F) (Fin.append I J) =
      (∑ i, ∑ k, L.omega x v k (I i) * array (L.e x) F (Function.update I i k) J) +
      (∑ i, ∑ k, L.omega x v k (J i) * array (L.e x) F I (Function.update J i k)) := by
  rw [Leaf.correction,Slot.action_apply,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,update_left,update_right,components_append,
    array,Matrix.of_apply]

/-- The frame components of the covariant derivative, with no bound on the frame. -/
theorem list_derivative {F : X → Tensor X p q} (hF : Regular F) (x v : X) :
    components (L.e x) p q (spatial L.P F x v) = L.derivative (L.list F) x v := by
  apply PiLp.ext
  intro w
  obtain ⟨⟨I,J⟩,rfl⟩ := (words p q).surjective w
  change components (L.e x) p q (spatial L.P F x v) (Fin.append I J) = _
  rw [components_append]
  change array (L.e x) (spatial L.P F x v) I J = _
  rw [moving L hF,Tensor.covar_apply,Leaf.derivative_apply,PiLp.sub_apply]
  change _ = _ - L.correction x v (components (L.e x) p q (F x)) (Fin.append I J)
  rw [correction_append]
  have he (i k) : rotation L x v (I i) k = -L.omega x v k (I i) := L.omega_skew _ _ _ _
  simp only [he,neg_mul,Finset.sum_neg_distrib]
  simp only [listD,rotation,Matrix.of_apply,
    show words p q (I,J) = Fin.append I J from rfl]
  abel

/-- The two rows of the covariant gradient in the frame of the leaf. -/
theorem list_slot {F : X → Tensor X p q} (hF : Regular F) (x : X) (i : Fin 2) :
    L.list (slot (spatialGradient L.P F) i) x = L.derivative (L.list F) x (axis i) := by
  rw [← list_derivative L hF]
  exact congrArg (components (L.e x) p q) (spatial_insert L.P F x (axis i))

end Curvature.Optical.Planar.LeafSlices
