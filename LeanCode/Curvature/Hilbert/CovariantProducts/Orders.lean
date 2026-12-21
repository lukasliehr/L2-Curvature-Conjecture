import Curvature.Hilbert.Commuted.Op
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Inserting a derivative slot into a binary contraction

For `st:hilbert-b:commuted` and `st:fm006-2:covariant-products`,
the new derivative always occupies the first output position.
The order maps below take the original slots to their new positions.
-/

open Module
noncomputable section

namespace Curvature.Hilbert.Commuted.Op
variable {r s t : ℕ} {ι : Type*}

def keep (e : Fin r ≃ Fin s) : Fin (r+1) ≃ Fin (s+1) :=
  (finSuccEquiv r).trans ((Equiv.optionCongr e).trans (finSuccEquiv s).symm)

theorem keep_cons (e : Fin r ≃ Fin s) (i : ι) (I : Fin s → ι) :
    Fin.cons i I ∘ keep e = Fin.cons i (I ∘ e) := by
  funext k
  cases k using Fin.cases <;> simp [keep]

def leftOrder (r s : ℕ) : Fin (r+1+s) ≃ Fin (r+s+1) := finCongr (by omega)

theorem append_left (i : ι) (I : Fin r → ι) (J : Fin s → ι) :
    Fin.cons i (Fin.append I J) ∘ leftOrder r s = Fin.append (Fin.cons i I) J := by
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro j
    rw [Fin.append_left,Function.comp_apply]
    cases j using Fin.cases with
    | zero =>
      rw [show leftOrder r s (Fin.castAdd s (0 : Fin (r+1))) = 0 by rfl,
        Fin.cons_zero,Fin.cons_zero]
    | succ j =>
      have he : leftOrder r s (Fin.castAdd s j.succ) = (Fin.castAdd s j).succ := by
        ext; rfl
      rw [he,Fin.cons_succ,Fin.cons_succ,Fin.append_left]
  · intro j
    have he : leftOrder r s (Fin.natAdd (r+1) j) = (Fin.natAdd r j).succ := by
      ext
      simp only [leftOrder,finCongr_apply,Fin.val_cast,Fin.val_natAdd,Fin.val_succ]
      omega
    rw [Fin.append_right,Function.comp_apply,he,Fin.cons_succ,Fin.append_right]

theorem flip_append (I : Fin r → ι) (J : Fin s → ι) :
    Fin.append I J ∘ finAddFlip = Fin.append J I := by
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro j; rw [Function.comp_apply,finAddFlip_apply_castAdd,Fin.append_right,Fin.append_left]
  · intro j; rw [Function.comp_apply,finAddFlip_apply_natAdd,Fin.append_left,Fin.append_right]

def rightOrder (r s : ℕ) : Fin (r+(s+1)) ≃ Fin (r+s+1) :=
  finAddFlip.trans ((leftOrder s r).trans (keep finAddFlip))

theorem append_right (i : ι) (I : Fin r → ι) (J : Fin s → ι) :
    Fin.cons i (Fin.append I J) ∘ rightOrder r s = Fin.append I (Fin.cons i J) := by
  change ((Fin.cons i (Fin.append I J) ∘ keep finAddFlip) ∘ leftOrder s r) ∘ finAddFlip = _
  rw [keep_cons,flip_append,append_left,flip_append]

def traceOrder (t : ℕ) : Equiv.Perm (Fin (t+1+1+1)) :=
  (Equiv.swap 0 (0 : Fin (t+1)).succ.succ).trans (Equiv.swap 0 (0 : Fin (t+1+1)).succ)

theorem trace_cons (i j k : ι) (J : Fin t → ι) :
    Fin.cons i (Fin.cons j (Fin.cons k J)) ∘ traceOrder t =
      Fin.cons k (Fin.cons i (Fin.cons j J)) := by
  funext a
  cases a using Fin.cases
  swap
  rename_i a
  cases a using Fin.cases
  swap
  rename_i a
  cases a using Fin.cases
  all_goals simp only [Function.comp_apply,traceOrder,Equiv.trans_apply,Equiv.swap_apply_def,
    Fin.succ_inj,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),ite_true,ite_false,
    Fin.cons_zero,Fin.cons_succ]

end Curvature.Hilbert.Commuted.Op
