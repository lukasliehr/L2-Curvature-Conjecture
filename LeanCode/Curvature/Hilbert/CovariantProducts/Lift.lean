import Curvature.Hilbert.CovariantProducts.Orders
import Curvature.Tensor.Insert

/-!
# Lifting a contraction through one covariant derivative

Act on the original slots and keep the new first slot free.
These constructions take place entirely in the metric-independent
syntax. Inserting a basis vector gives the original operation
applied to the corresponding derivative of one input.
-/

open Module
noncomputable section

namespace Curvature.Hilbert.Commuted.Op
open Tensor
open Tensor.WeightedContractions (permute permute_components tracePair tracePair_components)

variable {r s t u : ℕ}

def left : {t : ℕ} → Op r s t → Op (r+1) s (t+1)
  | _, .tensor => .perm .tensor (leftOrder r s)
  | _, .perm a e => .perm a.left (keep e)
  | t, .trace a => .trace (.perm a.left (traceOrder t))

def right : {t : ℕ} → Op r s t → Op r (s+1) (t+1)
  | _, .tensor => .perm .tensor (rightOrder r s)
  | _, .perm a e => .perm a.right (keep e)
  | t, .trace a => .trace (.perm a.right (traceOrder t))

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V) [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (hs : ∀ u v, L u v = L v u)

omit [FiniteDimensional ℝ V] in
theorem tensor_components (P : Tensor V 0 r) (Q : Tensor V 0 s) (I : Fin r → ι) (J : Fin s → ι) :
    components b 0 (r+s) (product P Q) (Fin.elim0,Fin.append I J) =
      components b 0 r P (Fin.elim0,I) * components b 0 s Q (Fin.elim0,J) := by
  have he := product_components b P Q Fin.elim0 Fin.elim0 I J
  have hi : Fin.append (Fin.elim0 : Fin 0 → ι) (Fin.elim0 : Fin 0 → ι) =
      (Fin.elim0 : Fin 0 → ι) := funext fun i => Fin.elim0 i
  rwa [hi] at he

theorem insert_permute (e : Fin t ≃ Fin u) (T : Tensor V 0 (t+1)) (i : ι) :
    Tensor.insert 0 (b i) (permute (keep e).symm T) = permute e.symm (Tensor.insert 0 (b i) T) := by
  apply (components b _ _).injective
  funext ij
  obtain ⟨I,J⟩ := ij
  rw [Subsingleton.elim I Fin.elim0,insert_basis,permute_components,permute_components,
    insert_basis,Equiv.symm_symm,Equiv.symm_symm,keep_cons]

include hs in
theorem insert_trace (T : Tensor V 0 (t+1+1+1)) (k : ι) :
    Tensor.insert 0 (b k) (tracePair L (permute (traceOrder t).symm T)) =
      tracePair L (Tensor.insert 0 (b k) T) := by
  apply (components b _ _).injective
  funext ij
  obtain ⟨I,J⟩ := ij
  rw [Subsingleton.elim I Fin.elim0,insert_basis,tracePair_components L b hs,
    tracePair_components L b hs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [permute_components,Equiv.symm_symm,trace_cons,insert_basis]

theorem insert_tensor_left (P : Tensor V 0 (r+1)) (Q : Tensor V 0 s) (i : ι) :
    Tensor.insert 0 (b i) (permute (leftOrder r s).symm (product P Q)) =
      product (Tensor.insert 0 (b i) P) Q := by
  apply (components b _ _).injective
  funext ij
  obtain ⟨I,J⟩ := ij
  rw [Subsingleton.elim I Fin.elim0,insert_basis,permute_components,Equiv.symm_symm,
    ← Fin.append_castAdd_natAdd (f := J),append_left,tensor_components,tensor_components,insert_basis]

theorem insert_tensor_right (P : Tensor V 0 r) (Q : Tensor V 0 (s+1)) (i : ι) :
    Tensor.insert 0 (b i) (permute (rightOrder r s).symm (product P Q)) =
      product P (Tensor.insert 0 (b i) Q) := by
  apply (components b _ _).injective
  funext ij
  obtain ⟨I,J⟩ := ij
  rw [Subsingleton.elim I Fin.elim0,insert_basis,permute_components,Equiv.symm_symm,
    ← Fin.append_castAdd_natAdd (f := J),append_right,tensor_components,tensor_components,insert_basis]

include hs

theorem insert_left (a : Op r s t) (P : Tensor V 0 (r+1)) (Q : Tensor V 0 s) (i : ι) :
    Tensor.insert 0 (b i) (a.left.eval L P Q) = a.eval L (Tensor.insert 0 (b i) P) Q := by
  induction a with
  | tensor => exact insert_tensor_left b P Q i
  | perm a e ih => rw [left,eval,insert_permute,ih]; rfl
  | trace a ih => rw [left,eval,eval,insert_trace L b hs,ih]; rfl

theorem insert_right (a : Op r s t) (P : Tensor V 0 r) (Q : Tensor V 0 (s+1)) (i : ι) :
    Tensor.insert 0 (b i) (a.right.eval L P Q) = a.eval L P (Tensor.insert 0 (b i) Q) := by
  induction a with
  | tensor => exact insert_tensor_right b P Q i
  | perm a e ih => rw [right,eval,insert_permute,ih]; rfl
  | trace a ih => rw [right,eval,eval,insert_trace L b hs,ih]; rfl

end Curvature.Hilbert.Commuted.Op
