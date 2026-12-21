import Curvature.Hilbert.Commuted.Op
import Mathlib.Tactic.FinCases

/-!
# Curvature action in a single covariant slot

For a slot `v`, the curvature and acted-on slots are exchanged
before the first two positions are traced. This is the unsigned
summand. The sign of the covariant commutator is applied to the
entire list.
-/

open Module
noncomputable section

namespace Curvature.Hilbert.Commuted

variable {s : ℕ} {ι : Type*}

def actionOrder (v : Fin s) : Fin (4+s) ≃ Fin (s+2+2) :=
  (finCongr (by omega)).trans (Equiv.swap (Fin.succ 0) v.succ.succ.succ.succ)

def action (v : Fin s) : Op 4 s (s+2) :=
  .trace (.perm .tensor (actionOrder v))

theorem actionOrder_labels (v : Fin s) (x y i j : ι) (J : Fin s → ι) :
    Fin.cons x (Fin.cons y (Fin.cons i (Fin.cons j J))) ∘ actionOrder v =
      Fin.append ![x,J v,i,j] (Function.update J v y) := by
  let e : Fin (4+s) ≃ Fin (s+2+2) := finCongr (by omega)
  let k := v.succ.succ.succ.succ
  let l : Fin (s+2+2) := Fin.succ 0
  have he (z) : actionOrder v z = Equiv.swap l k (e z) := rfl
  funext z
  refine Fin.addCases ?_ ?_ z
  · intro a
    rw [Function.comp_apply,he,Fin.append_left]
    have hn : e (Fin.castAdd s a) ≠ k := by
      intro h
      have hh := congrArg Fin.val h
      simp only [e,k,finCongr_apply,Fin.val_cast,Fin.val_castAdd,Fin.val_succ] at hh
      omega
    by_cases h : a = 1
    · subst a
      rw [show e (Fin.castAdd s 1) = l from rfl,Equiv.swap_apply_left]
      simp only [k,Fin.cons_succ]
      rfl
    · have h' : e (Fin.castAdd s a) ≠ l := by
        intro he'
        have hh := congrArg Fin.val he'
        change a.val = 1 at hh
        exact h (Fin.ext hh)
      rw [Equiv.swap_apply_of_ne_of_ne h' hn]
      fin_cases a <;> first | rfl | exact (h rfl).elim
  · intro a
    have h : e (Fin.natAdd 4 a) = a.succ.succ.succ.succ := by
      ext
      simp only [e,finCongr_apply,Fin.val_cast,Fin.val_natAdd,Fin.val_succ]
      omega
    rw [Function.comp_apply,he,h,Fin.append_right]
    by_cases ha : a = v
    · subst a
      rw [show v.succ.succ.succ.succ = k from rfl,Equiv.swap_apply_right,Function.update_self]
      rfl
    · have h₁ : a.succ.succ.succ.succ ≠ l := by
        intro hh
        have h' := congrArg Fin.val hh
        simp only [l,Fin.val_succ,Fin.val_zero] at h'
        omega
      have h₂ : a.succ.succ.succ.succ ≠ k := fun he' =>
        ha (by simpa only [k,Fin.succ_inj] using he')
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,Function.update_of_ne ha]
      simp only [Fin.cons_succ]

end Curvature.Hilbert.Commuted
