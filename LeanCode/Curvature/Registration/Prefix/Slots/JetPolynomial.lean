import Curvature.Registration.Prefix.Slots.Exchange

/-!
# Reduction to spatial connection entries

For `jet:slot`, if the last derivative direction is spatial, move it
to the front by adjacent interchanges. For a time direction use either
the cyclic identity or the zero divergence to replace it by a spatial
direction. This gives the spatial polynomial without ever commuting
spatial letters inside a connection word.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


variable {q : ℕ}

theorem separate (l : List Slot) (hl : 4 ≤ l.length) :
    ∃ (I : List Slot) (a b c d : Slot), l = I ++ [a,b,c,d] := by
  have hh : 4 ≤ l.reverse.length := by simpa using hl
  obtain ⟨d,c,b,a,I,he⟩ : ∃ d c b a I, l.reverse = d::c::b::a::I := by
    generalize l.reverse = r at *
    rcases r with _|⟨d,_|⟨c,_|⟨b,_|⟨a,I⟩⟩⟩⟩ <;> simp_all
  exact ⟨I.reverse,a,b,c,d,by simpa using congrArg List.reverse he⟩

theorem leading_spatial (ih : Lower.{u} q) (i : Spatial) (l : List Slot)
    (hl : 4 ≤ l.length) (he : l.length + 1 = 4+q) :
    Poly false (q+1) (w.{u} (i.succ::l)) := by
  rw [derivative i.succ l hl]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
  rw [Nat.add_comm 1 n]
  refine ((ih n (by omega) l (by omega)).spatial i).sub (Poly.sum fun t =>
    Poly.sum fun a => ?_)
  simpa only [zero_add] using
    (spatial_coeff i a (l.get t)).mul (ih n (by omega) (l.set t.val a) (by simp; omega))

theorem any_spatial (ih : Lower.{u} q) (A : List Slot) (i : Spatial) (l : List Slot)
    (hl : 4 ≤ l.length) (he : A.length+1+l.length = 4+q) :
    Poly false (q+1) (w.{u} (A ++ i.succ::l)) := by
  induction A using List.reverseRecOn generalizing l with
  | nil => exact leading_spatial ih i l hl (by simp at he; omega)
  | append_singleton A a h =>
    simp only [List.length_append,List.length_singleton] at he
    rw [List.append_assoc,List.singleton_append]
    have hm := h (a::l) (by simp; omega) (by simp; omega)
    have hk := (swap_error ih A a i.succ l hl (by omega)).poly
    exact (sub_add_cancel _ _ : w.{u} (A ++ a::i.succ::l) - w (A ++ i.succ::a::l) +
      w (A ++ i.succ::a::l) = _ ) ▸ hk.add hm

theorem last_time (ih : Lower.{u} q) (A : List Slot) (a b c e : Slot)
    (he : A.length + 1 = q) : Poly false (q+1) (w.{u} (A ++ [0,a,b,c,e])) := by
  cases a using Fin.cases with
  | zero =>
    rw [time_div]
    exact Poly.sum fun i => any_spatial ih A i [i.succ,b,c,e] le_rfl (by simp; omega)
  | succ a =>
    cases b using Fin.cases with
    | zero =>
      rw [show A ++ [0,a.succ,0,c,e] = (A ++ [0]) ++ [a.succ,0,c,e] by simp,
        skew,List.append_assoc,List.singleton_append,time_div]
      exact (Poly.sum fun i => any_spatial ih A i [i.succ,a.succ,c,e] le_rfl (by simp; omega)).neg
    | succ b =>
      rw [cyclic]
      exact (any_spatial ih A a [0,b.succ,c,e] le_rfl (by simp; omega)).sub
        (any_spatial ih A b [0,a.succ,c,e] le_rfl (by simp; omega))

theorem jet_poly (q : ℕ) (l : List Slot) (hl : l.length = 4+q) :
    Poly false (q+1) (w.{u} l) := by
  induction q using Nat.strong_induction_on generalizing l with
  | h q ih =>
    obtain ⟨A,a,b,c,e,rfl⟩ := separate l (by omega)
    have hA : A.length = q := by simp at hl; omega
    have H : Lower.{u} q := ih
    cases A using List.reverseRecOn with
    | nil =>
      have hz : q = 0 := hA.symm
      rw [hz]
      exact curvature ..
    | append_singleton A i =>
      simp only [List.length_append,List.length_singleton] at hA
      rw [List.append_assoc,List.singleton_append]
      cases i using Fin.cases with
      | zero => exact last_time H A a b c e hA
      | succ i => exact any_spatial H A i _ le_rfl (by simp; omega)

theorem lower (q : ℕ) : Lower.{u} q := fun n _ l h => jet_poly n l h

/-- Move a distinguished derivative through exactly the preceding
letters, preserving the order of every other derivative. -/
theorem move_error (P : List Slot) (a : Slot) (l : List Slot)
    (hl : 4 ≤ l.length) (hq : P.length+1+l.length = 4+q) :
    Quadratic q (w.{u} (P ++ a::l) - w (a::(P ++ l))) := by
  induction P using List.reverseRecOn generalizing l with
  | nil => simp only [List.nil_append,sub_self]; exact .zero _
  | append_singleton P b ih =>
    simp only [List.length_append,List.length_singleton] at hq
    have he := (swap_error (lower.{u} q) P b a l hl (by omega)).add
      (ih (b::l) (by simp; omega) (by simp; omega))
    rw [sub_add_sub_cancel] at he
    simpa only [List.append_assoc,List.singleton_append] using he

end Curvature.Registration.Prefix.Slots
