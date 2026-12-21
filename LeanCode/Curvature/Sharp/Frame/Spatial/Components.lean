import Curvature.Sharp.Frame.Spatial.Array

/-!
# Slot signs in an orthonormal frame

The minus-transposed action on the upper slots is identical
to the lower action because the moving connection is skew.
The two disjoint sums are the sum over the flattened word.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis)
open Heat.Plane (Comparable)
open Tensor (Entries MatrixJet transition frameMatrix covar act)
variable {K : ℝ} {p q : ℕ}

local notation "I₀" => 𝓘(ℝ,X)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

namespace Spatial

theorem update_left (I : Word p) (J : Word q) (i : Fin p) (k : Fin 2) :
    Function.update (Fin.append I J) (Fin.castAdd q i) k =
      Fin.append (Function.update I i k) J := by
  funext l
  refine Fin.addCases (fun a => ?_) (fun b => ?_) l
  · simp only [Function.update_apply,Fin.castAdd_inj,Fin.append_left]
  · have hn : Fin.natAdd p b ≠ Fin.castAdd q i := by
      intro he
      have hh := congrArg Fin.val he
      simp at hh
      omega
    rw [Function.update_of_ne hn,Fin.append_right,Fin.append_right]

theorem update_right (I : Word p) (J : Word q) (i : Fin q) (k : Fin 2) :
    Function.update (Fin.append I J) (Fin.natAdd p i) k =
      Fin.append I (Function.update J i k) := by
  funext l
  refine Fin.addCases (fun a => ?_) (fun b => ?_) l
  · have hn : Fin.castAdd q a ≠ Fin.natAdd p i := by
      intro he
      have hh := congrArg Fin.val he
      simp at hh
      omega
    rw [Function.update_of_ne hn,Fin.append_left,Fin.append_left]
  · have he : Fin.natAdd p b = Fin.natAdd p i ↔ b = i := by simp [Fin.ext_iff]
    simp only [Function.update_apply,he,Fin.append_right]

end Spatial

namespace Leaf

open Spatial
variable (L : Leaf K)

theorem correction_append (x v : X) (F : Tensor X p q) (I : Word p) (J : Word q) :
    L.correction x v (components (L.e x) p q F) (Fin.append I J) =
      (∑ i, ∑ k, L.omega x v k (I i) * array (L.e x) F (Function.update I i k) J) +
      (∑ i, ∑ k, L.omega x v k (J i) * array (L.e x) F I (Function.update J i k)) := by
  rw [correction,Slot.action_apply,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,update_left,update_right,components_append,
    array,Matrix.of_apply]

theorem spatial_apply {F : X → Tensor X p q} (hF : Regular F) (x v : X) :
    components (L.e x) p q (spatial L.P F x v) = L.derivative (L.list F) x v := by
  apply PiLp.ext
  intro w
  obtain ⟨⟨I,J⟩,rfl⟩ := (words p q).surjective w
  change components (L.e x) p q (spatial L.P F x v) (Fin.append I J) = _
  rw [components_append]
  change array (L.e x) (spatial L.P F x v) I J = _
  rw [L.spatial_moving hF,Tensor.covar_apply,derivative_apply,PiLp.sub_apply]
  change _ = _ - L.correction x v (components (L.e x) p q (F x)) (Fin.append I J)
  rw [L.correction_append]
  have he (i k) : L.omegaMatrix x v (I i) k = -L.omega x v k (I i) := L.omega_skew _ _ _ _
  simp only [he,neg_mul,Finset.sum_neg_distrib]
  simp only [listD,omegaMatrix,Matrix.of_apply,
    show words p q (I,J) = Fin.append I J from rfl]
  abel

theorem component_identity {F : X → Tensor X p q} (hF : Regular F) (x v : X)
    (w : Word (p+q)) :
    fderiv ℝ (L.list F) x v w = components (L.e x) p q (spatial L.P F x v) w +
      ∑ i, ∑ k, L.omega x v k (w i) * L.list F x (Function.update w i k) := by
  rw [L.spatial_apply hF,derivative_apply,PiLp.sub_apply,correction,Slot.action_apply,
    sub_add_cancel]

end Leaf
end Curvature.Sharp.Frame
