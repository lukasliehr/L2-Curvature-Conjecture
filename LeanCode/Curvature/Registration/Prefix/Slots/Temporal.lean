import Curvature.Registration.Prefix.Slots.Polynomial

/-!
# One temporal derivative of a spatial word

For `jet:slot`, commuting the temporal derivative through one spatial
letter introduces the ordinary connection matrix only. The final time
derivative of a connection coefficient is always on a spatial component.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


variable {f : Field.{u}} {n : ℕ}

theorem commute_time (h : Smooth f) (i : Spatial) :
    d 0 (d i.succ f) = d i.succ (d 0 f) +
      ∑ l, (coeff 0 l i.succ - coeff i.succ l 0) * d l f := by
  funext R p
  let C := R.C
  have he := Connection.bracket_action (X := C.e 0) (Y := C.e i.succ)
    C.metric.toSmoothMetric (C.smooth 0) (C.smooth i.succ) (h R) p
  rw [Connection.D,C.bracket_frame,map_sum] at he
  simp only [map_smul,smul_eq_mul,C.structure_eq] at he
  rw [add_comm]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Pi.sub_apply]
  exact (sub_eq_iff_eq_add.mp he.symm)

theorem mixed_entry (w : Word n) (i : Spatial) (b c : Slot) (a : Slot) :
    Mixed (n+1) (d a (A.{u} w i.succ b c)) := by
  induction n generalizing a with
  | zero =>
    cases a using Fin.cases with
    | zero => exact .temporal Fin.elim0 i b c
    | succ j => exact .ordinary ((Poly.entry w i.succ b c (.inl rfl)).spatial j)
  | succ n ih =>
    cases a using Fin.cases with
    | succ j => exact .ordinary ((Poly.entry w i.succ b c (.inl rfl)).spatial j)
    | zero =>
      rw [show w = cons (w 0) (Fin.tail w) from (Fin.cons_self_tail _).symm,A_succ,
        commute_time (A_smooth _ _ _ _)]
      refine (Mixed.spatial (ih (Fin.tail w) 0) _).add (Mixed.sum fun l => ?_)
      have hp : Poly true 0 (coeff.{u} 0 l (w 0).succ - coeff (w 0).succ l 0) :=
        (Poly.entry _ _ _ _ (.inl rfl)).sub (.entry _ _ _ _ (.inl rfl))
      simpa only [zero_add] using Mixed.mul hp (ih (Fin.tail w) l)

theorem Poly.derivative (h : Poly false n f) (a : Slot) : Mixed (n+1) (d a f) := by
  induction h with
  | zero => rw [d_zero]; exact .ordinary (.zero _)
  | entry w i b c hi =>
    cases i using Fin.cases with
    | zero => simp at hi
    | succ i => exact mixed_entry w i b c a
  | add h k h' k' => rw [d_add a h.smooth k.smooth]; exact h'.add k'
  | scale c h h' => rw [d_smul a c h.smooth]; exact h'.scale c
  | @mul m n f g h k h' k' =>
    rw [d_mul a h.smooth k.smooth]
    have hh := h'.mul_right k.full
    rw [show m+1+n+1 = m+n+1+1 by omega] at hh
    exact hh.add (Mixed.mul (n := n+1) h.full k')

end Curvature.Registration.Prefix.Slots
