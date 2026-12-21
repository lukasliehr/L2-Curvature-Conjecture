import Curvature.Hilbert.Commuted.Term

/-!
# Grouping universal terms by curvature order

The list for a fixed pair of indices is obtained by filtering the
universal recursion. Dependent transports below change only the
proof that the two derivative counts have the stated sum.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Hilbert.Commuted
open Tensor Tensor.WeightedContractions
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {r s t u : ℕ} {p : M}
local notation "b" => Initial.basis
local notation "Rg" => Tensor.RegularOn b ∞
local notation "D" => Tensor.covariantDerivative b hg.toSmoothMetric

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] tangent
variable {m : ℕ}

namespace Term

def align {a q k n : ℕ} (ha : a = k) (hq : q = n) (op : Op (4+a) q m) : Op (4+k) n m :=
  ha ▸ hq ▸ op

theorem aligned {a q k n : ℕ} (ha : a = k) (hq : q = n) (op : Op (4+a) q m) (w : M → ℝ) :
    (align ha hq op).field hg (hg.jetTensor k) (jet hg w n) =
      op.field hg (hg.jetTensor a) (jet hg w q) := by
  subst k n
  rfl

def pick (i : Fin m) : Term m → List (Op (4+i.val) (m-i.val) m)
  | .mk a q _ _ op => if h : a = i.val then [align h (by omega) op] else []

end Term

def group (l : List (Term m)) (i : Fin m) : List (Op (4+i.val) (m-i.val) m) :=
  l.flatMap (Term.pick i)

def fields (l : List (Op r s t)) (P : Field X M 0 r) (Q : Field X M 0 s) : Field X M 0 t :=
  (l.map (fun op => op.field hg P Q)).sum

theorem fields_append (l z : List (Op r s t)) (P : Field X M 0 r) (Q : Field X M 0 s) :
    fields hg (l ++ z) P Q = fields hg l P Q + fields hg z P Q := by
  rw [fields,List.map_append,List.sum_append]
  rfl

theorem Term.recover (w : M → ℝ) (u : Term m) :
    (∑ i : Fin m, fields hg (u.pick i) (hg.jetTensor i.val) (jet hg w (m-i.val))) =
      u.value hg w := by
  cases u with
  | mk a q hq ha op =>
    let j : Fin m := ⟨a,by omega⟩
    rw [Finset.sum_eq_single j]
    · rw [Term.pick,dif_pos (show a = j.val by rfl),fields,List.map_singleton,List.sum_singleton,
        Term.aligned hg,Term.value]
    · intro i _ hi
      have hh : a ≠ i.val := fun h => hi (Fin.ext h.symm)
      rw [Term.pick,dif_neg hh]
      rfl
    · simp

theorem grouped (l : List (Term m)) (w : M → ℝ) :
    (∑ i : Fin m, fields hg (group l i) (hg.jetTensor i.val) (jet hg w (m-i.val))) =
      total hg w l := by
  induction l with
  | nil => simp [fields,group,total]
  | cons u l ih =>
    simp only [group,List.flatMap_cons,fields_append,Finset.sum_add_distrib,Term.recover hg]
    unfold group at ih
    rw [ih,total,total,List.map_cons,List.sum_cons]

end Curvature.Hilbert.Commuted
