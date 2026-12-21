import Curvature.Registration.Prefix.Slots.JetPolynomial
import Curvature.Registration.Prefix.Slots.Error

/-!
# Simultaneous linear representation at a derivative slot

For `jet:slot`, a single coefficient array works for every value of
the distinguished slot. All other terms are sums of differentiated
spatial errors and products with at least two factors.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


variable {m n : ℕ} {f g : Field.{u}}

theorem Quadratic.error (h : Quadratic n f) : Error n f := by
  induction h with
  | zero => exact .zero _
  | prod h k => exact .product (.ordinary h.full) (.ordinary k.full)
  | add _ _ h k => exact h.add k
  | scale c _ h => exact h.scale c

theorem Poly.represent (h : Poly false n f) :
    ∃ c : Index n → ℝ, ∀ a, Error n (d a f - lead c a) := by
  induction h with
  | zero n =>
    refine ⟨0,fun a => ?_⟩
    simp only [lead,Pi.zero_apply,zero_smul,Finset.sum_const_zero,d_zero,sub_zero]
    exact .zero _
  | entry w i b k hi =>
    cases i using Fin.cases with
    | zero => simp at hi
    | succ i =>
      obtain ⟨c,hc⟩ := curl_linear.{u} w i b k
      refine ⟨c,fun a => ?_⟩
      have hh := Error.linear.{u} a w i b k
      rw [residual_eq,hc,d_sub _ (A_smooth _ _ _ _) (combo_smooth _),lead_eq] at hh
      exact hh
  | add h k h' k' =>
    obtain ⟨a,ha⟩ := h'
    obtain ⟨b,hb⟩ := k'
    refine ⟨a+b,fun i => ?_⟩
    rw [d_add i h.smooth k.smooth,lead_add,add_sub_add_comm]
    exact (ha i).add (hb i)
  | scale c h h' =>
    obtain ⟨a,ha⟩ := h'
    refine ⟨c • a,fun i => ?_⟩
    rw [d_smul i c h.smooth,lead_smul,← smul_sub]
    exact (ha i).scale c
  | @mul m n f g h k _ _ =>
    refine ⟨0,fun i => ?_⟩
    simp only [lead,Pi.zero_apply,zero_smul,Finset.sum_const_zero,sub_zero]
    rw [d_mul i h.smooth k.smooth]
    have hh := Error.product (h.derivative i) (.ordinary k.full)
    rw [show m+1+n = m+n+1 by omega] at hh
    exact hh.add (Error.product (n := n+1) (.ordinary h.full) (k.derivative i))

theorem component_error (l : List Slot) (hl : l.length = 4+n) (a : Slot) :
    Error (n+1) (w.{u} (a::l) - d a (w l)) := by
  rw [derivative a l (by omega),sub_right_comm,sub_self,zero_sub]
  refine Error.neg (Error.sum fun i => Error.sum fun k => ?_)
  have ha : Poly true 0 (coeff.{u} a k (l.get i)) := .entry _ _ _ _ (.inl rfl)
  have hb := jet_poly.{u} n (l.set i.val k) (by simpa using hl)
  simpa only [zero_add] using Error.product (Mixed.ordinary ha) (Mixed.ordinary hb.full)

theorem represent_slot (P Q : List Slot) (a b c e : Slot) (hs : P.length+1+Q.length = n) :
    ∃ C : Index n → ℝ, ∀ i : Slot,
      Error n (w.{u} (P ++ i::(Q ++ [a,b,c,e])) - lead C i) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  rw [Nat.add_comm 1 m] at *
  let l := P ++ (Q ++ [a,b,c,e])
  have hl : l.length = 4+m := by simp [l]; omega
  obtain ⟨C,hC⟩ := (jet_poly.{u} m l hl).represent
  refine ⟨C,fun i => ?_⟩
  have hh := (move_error.{u} (q := m+1) P i (Q ++ [a,b,c,e]) (by simp)
    (by simp; omega)).error
  have ha := (hh.add (component_error l hl i)).add (hC i)
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at ha
  exact ha

end Curvature.Registration.Prefix.Slots
