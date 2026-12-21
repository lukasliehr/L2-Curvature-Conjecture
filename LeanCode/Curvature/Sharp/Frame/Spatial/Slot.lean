import Curvature.Sharp.Frame.Spatial.Components

/-!
# Covariant derivative of the first covector slot

Insert a fixed coordinate vector into a tensor. Its covariant
derivative contributes a Christoffel term, exactly the correction
in the connection on bundle-valued one-forms.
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

def slot (W : X → Tensor X p (q+1)) (j : Fin 2) (x : X) :=
  Tensor.insert 0 (axis j) (W x)

namespace Spatial

theorem slot_entry (W : X → Tensor X p (q+1)) (j : Fin 2) (x : X)
    (I : Word p) (J : Word q) :
    Tensor.components basis p q (slot W j x) (I,J) =
      Tensor.components basis p (q+1) (W x) (I,Fin.cons j J) := by
  rw [slot,show axis j = basis j from by simp [basis,axis],Tensor.insert_basis]

theorem slot_regular {W : X → Tensor X p (q+1)} (hw : Regular W) (j : Fin 2) :
    Regular (slot W j) := by
  intro I J
  simp only [slot_entry]
  exact hw _ _

theorem slot_direction (W : X → Tensor X p (q+1)) (j : Fin 2) (x v : X)
    (I : Word p) (J : Word q) :
    directional (slot W j) x v I J = directional W x v I (Fin.cons j J) := by
  simp only [directional,Matrix.of_apply,slot_entry]

theorem slot_array (W : X → Tensor X p (q+1)) (j : Fin 2) (x : X)
    (I : Word p) (J : Word q) :
    array basis (slot W j x) I J = array basis (W x) I (Fin.cons j J) :=
  slot_entry W j x I J

theorem slot_spatial (P : Comparable K) (W : X → Tensor X p (q+1)) (x : X) (i j : Fin 2) :
    spatial P (slot W j) x (axis i) - (∑ k, P.Γ k i j x • slot W k x) =
      Tensor.insert 0 (axis j) (spatial P W x (axis i)) := by
  apply (Tensor.components basis _ _).injective
  funext ij
  obtain ⟨I,J⟩ := ij
  rw [map_sub,map_sum,Pi.sub_apply,Finset.sum_apply]
  have hi (F : Tensor X p (q+1)) :
      Tensor.components basis p q (Tensor.insert 0 (axis j) F) (I,J) =
        array basis F I (Fin.cons j J) :=
    slot_entry (fun _ => F) j x I J
  rw [hi]
  change array basis (spatial P (slot W j) x (axis i)) I J - _ = _
  rw [spatial_array,spatial_array,Tensor.covar_apply,Tensor.covar_apply,Fin.sum_univ_succ (n := q)]
  simp only [slot_direction,slot_array,Fin.cons_zero,Fin.cons_succ,Fin.update_cons_zero,
    ← Fin.cons_update,map_smul,Pi.smul_apply,smul_eq_mul,slot_entry,gamma_apply]
  simp only [array,Matrix.of_apply]
  abel

end Spatial
end Curvature.Sharp.Frame
