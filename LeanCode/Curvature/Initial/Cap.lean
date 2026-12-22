import Curvature.Initial.Cap.Low
import Curvature.Initial.Cap.Dyadic

/-!
# Physical cap estimates on the overlap and at infinity

Definition 72.15, `st:fm096-2:cap-data`, and Lemma 72.17,
`st:a16-optical-cap:metric`. All constants are chosen before the
input. The dyadic sequence belongs to the individual input and is
shared by every derivative order. The zero datum is allowed.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Cap
open Extension.Classical (Choices Setup X radius)
open Annulus (CutoffInput Parameters)

variable {c : Choices} {S : Setup c} {p : Parameters S}

def constant (p : Parameters S) (m : ℕ) :=
  max (max (25 * p.W.C) (overlapCost p m)) (max p.W.C (decayCost p m))

theorem constant_pos (p : Parameters S) (m : ℕ) : 0 < constant p m :=
  (overlapCost_pos p m).trans_le ((le_max_right _ _).trans (le_max_left _ _))

structure Estimates (D : CutoffInput p) (C : ℕ → ℝ) (e : ℕ → ℝ) : Prop where
  low_bound : low D.h D.l ≤ ENNReal.ofReal (C 1 * D.d.η.toReal)
  overlap_bound : ∀ m, shellNorm D.h D.l m + shellNorm D.g D.k m ≤
    ENNReal.ofReal (C m * D.d.η.toReal)
  nonneg : ∀ j, 0 ≤ e j
  summable : Summable (fun j => e j ^ 2)
  square : (∑' j, e j ^ 2) ≤ C 0 * D.d.η.toReal ^ 2
  decay : ∀ m j : ℕ, ∀ x : X, radius j ≤ ‖x‖ → ‖x‖ ≤ 2*radius j → ∀ l ≤ m,
    ‖ordered l (fun y => D.h y - 1) x‖ + radius j * ‖ordered l D.l x‖ ≤
      C m * radius j ^ (-1/2-(l:ℝ)) * e j

theorem estimates (D : CutoffInput p) : Estimates D (constant p) (E D) where
  low_bound := (low_bound D).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_left _ _)) ENNReal.toReal_nonneg))
  overlap_bound m := (both_shells D m).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      ENNReal.toReal_nonneg))
  nonneg := E_nonneg D
  summable := (E_sum D).summable
  square := (E_bound D).trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg _))
  decay m j _ hx hx' l hl := (dyadic D m j hx hx' l hl).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg (Extension.Classical.Final.radius_pos _).le _)) (E_nonneg D j))

theorem physical_coefficients (p : Parameters S) :
    0 < p.η₁ ∧ ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ D : CutoffInput p, ∃ e : ℕ → ℝ, Estimates D C e :=
  ⟨p.eta_range.1,constant p,constant_pos p,fun D => ⟨E D,estimates D⟩⟩

end Curvature.Initial.Cap
