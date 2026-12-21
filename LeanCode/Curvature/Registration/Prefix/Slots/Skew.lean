import Curvature.Registration.Prefix.Slots.Representation

/-!
# Moving the leading derivative to the alternating pair

For `jet:slot`, the positive orders use the differentiated cyclic
identity. At order zero use the original Cartan remainder, with exactly
the row sign prescribed by the metric.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


open Commute (entries)

variable {n : ℕ}

abbrev SkewCoeffs (n : ℕ) := Slot → Slot → Slot → Index n → ℝ

def skewLead (C : SkewCoeffs n) (a b x y : Slot) : Field.{u} :=
  lead (C b x y) a - lead (C a x y) b

theorem skew_positive (J : List Slot) (hJ : J.length = n) (hn : 0 < n) :
    ∃ C : SkewCoeffs n, ∀ a b x y, Error n (w.{u} (J ++ [a,b,x,y]) - skewLead C a b x y) := by
  cases J using List.reverseRecOn with
  | nil => simp at hJ; omega
  | append_singleton P i =>
    have hp : P.length + 1 + ([] : List Slot).length = n := by simpa using hJ
    choose C hc using fun b x y => represent_slot.{u} P [] i b x y hp
    refine ⟨C,fun a b x y => ?_⟩
    rw [List.append_assoc,List.singleton_append,cyclic,skewLead,sub_sub_sub_comm]
    exact (hc b x y a).sub (hc a x y b)

def principal (a b c : Slot) : Field.{u} :=
  fun R p => R.potential.leading R.C a p b c

theorem principal_linear (a b c : Slot) : Linear 0 (principal.{u} a b c) := by
  cases a using Fin.cases with
  | zero => exact .zero _
  | succ a =>
    have he : principal.{u} a.succ b c = curl Fin.elim0 a b c := by
      funext R p
      change R.potential.curl R.C a p b c = _
      rw [R.potential.curl_entry]
      simp only [curl,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rfl
    rw [he]
    exact curl_linear _ _ _ _

theorem cartan_remainder (a b c e : Slot) :
    w.{u} [a,b,c,e] = Connection.sign c •
      (d a (principal b c e) - d b (principal a c e)) + signedZ a b c e := by
  funext R p
  change entries R.C.metric.toSmoothMetric (R.C.frame p) _ = _
  rw [Commute.four]
  change R.C.metric.four p (R.C.e a p) (R.C.e b p) (R.C.e c p) (R.C.e e p) = _
  rw [R.C.four_eq_F,R.potential.decomposition]
  simp only [Connection.lower,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply,mul_add]
  rfl

theorem skew_zero : ∃ C : SkewCoeffs 0, ∀ a b c e,
    w.{u} [a,b,c,e] - skewLead C a b c e = signedZ a b c e := by
  choose L hL using principal_linear.{u}
  refine ⟨fun b c e => Connection.sign c • L b c e,fun a b c e => ?_⟩
  rw [cartan_remainder,hL,hL,lead_eq,lead_eq,skewLead,lead_smul,lead_smul,smul_sub,
    add_sub_cancel_left]

theorem signedZ_smooth (a b c e : Slot) : Smooth (signedZ.{u} a b c e) := by
  obtain ⟨C,hC⟩ := skew_zero.{u}
  rw [← hC]
  exact (w_smooth le_rfl).sub ((lead_smooth _ _).sub (lead_smooth _ _))

end Curvature.Registration.Prefix.Slots
