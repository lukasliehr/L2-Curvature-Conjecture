import Curvature.Registration.Prefix.Slots.Temporal
import Curvature.Registration.Prefix.Budgets.Conditions

/-!
# The permitted linear entries of the potential

For `jet:slot`, every spatial curl uses the prescribed ordered word.
The alternating symbol eliminates repeated spatial indices, and skewness
of the lowered potential eliminates its diagonal entries.
-/

open Filter Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Curvature.Terminal
open Connection (Mat)
local notation "A₄" => 𝓡∂ 4
universe u


abbrev Index (n : ℕ) := Word n × Jets.AtomIndex

variable {n : ℕ}

def atom (h : Index n) : Field.{u} :=
  d h.2.val.1.succ (B h.1 h.2.val.2.1 h.2.val.2.2.1 h.2.val.2.2.2)

def combo (c : Index n → ℝ) : Field.{u} := ∑ h, c h • atom h

def lead (c : Index n → ℝ) (a : Slot) : Field.{u} :=
  ∑ h, c h • d a (atom h)

def Linear (n : ℕ) (f : Field.{u}) := ∃ c : Index n → ℝ, f = combo c

theorem atom_smooth (h : Index n) : Smooth (atom.{u} h) := (B_smooth _ _ _ _).d _

theorem combo_smooth (c : Index n → ℝ) : Smooth (combo.{u} c) :=
  Smooth.sum fun i => (atom_smooth i).smul (c i)

theorem lead_smooth (c : Index n → ℝ) (a : Slot) : Smooth (lead.{u} c a) :=
  Smooth.sum fun i => ((atom_smooth i).d a).smul (c i)

theorem lead_eq (c : Index n → ℝ) (a : Slot) :
    d a (combo.{u} c) = lead c a := by
  rw [combo,d_sum a (fun i => (atom_smooth i).smul (c i))]
  exact Finset.sum_congr rfl fun h _ => d_smul a (c h) (atom_smooth h)

theorem lead_add (c g : Index n → ℝ) (a : Slot) :
    lead.{u} (c+g) a = lead c a + lead g a := by
  simp only [lead,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem lead_smul (t : ℝ) (c : Index n → ℝ) (a : Slot) :
    lead.{u} (t • c) a = t • lead c a := by
  simp only [lead,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul]

theorem Linear.zero (n : ℕ) : Linear n (0 : Field.{u}) :=
  ⟨0,by simp [combo]⟩

theorem Linear.atom (h : Index n) : Linear n (atom.{u} h) := by
  classical
  exact ⟨Pi.single h 1,by simp [combo,Pi.single_apply,ite_smul]⟩

theorem Linear.smul {f : Field.{u}} (c : ℝ) (hf : Linear n f) : Linear n (c • f) := by
  obtain ⟨a,rfl⟩ := hf
  exact ⟨c • a,by simp only [combo,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul]⟩

theorem Linear.add {f g : Field.{u}} (hf : Linear n f) (hg : Linear n g) : Linear n (f+g) := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  exact ⟨a+b,by simp only [combo,Pi.add_apply,add_smul,Finset.sum_add_distrib]⟩

theorem Linear.sum {ι : Type*} [Fintype ι] {F : ι → Field.{u}} (h : ∀ i, Linear n (F i)) :
    Linear n (∑ i, F i) := by
  classical
  suffices ∀ S : Finset ι, Linear n (∑ i ∈ S, F i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i S hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem B_diagonal (w : Word n) (i : Spatial) (a : Slot) :
    B.{u} w i a a = 0 := by
  funext R p
  have hh := Connection.word_skew (I := A₄) (Orders.directions R w)
    (R.potential.skew i) p a a
  change Connection.sign a * B w i a a R p = -(Connection.sign a * B w i a a R p) at hh
  have ht := Connection.sign_mul a
  change B w i a a R p = 0
  exact (mul_eq_zero.mp (show Connection.sign a * B w i a a R p = 0 by linarith)).resolve_left
    (by intro h; rw [h,zero_mul] at ht; exact zero_ne_one ht)

def curl (w : Word n) (i : Spatial) (a b : Slot) : Field.{u} :=
  ∑ v, ∑ k, WeylArray.epsilon i v k • d v.succ (B w k a b)

theorem curl_linear (w : Word n) (i : Spatial) (a b : Slot) :
    Linear n (curl.{u} w i a b) := by
  refine Linear.sum fun v => Linear.sum fun k => ?_
  by_cases hv : v = k
  · subst k
    have hh : WeylArray.epsilon i v v = 0 := by fin_cases i <;> fin_cases v <;> rfl
    rw [hh,zero_smul]
    exact .zero _
  by_cases ha : a = b
  · subst b
    rw [B_diagonal,d_zero,smul_zero]
    exact .zero _
  exact Linear.smul _ (Linear.atom (w,⟨(v,k,a,b),hv,ha⟩))

def residual (w : Word n) (i : Spatial) (a b : Slot) : Field.{u} :=
  fun R p => Orders.error R n (w,i) p a b

theorem residual_eq (w : Word n) (i : Spatial) (a b : Slot) :
    residual.{u} w i a b = A w i.succ a b - curl w i a b := by
  funext R p
  simp only [residual,Orders.error,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,curl,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply]
  rfl

theorem residual_smooth (w : Word n) (i : Spatial) (a b : Slot) :
    Smooth (residual.{u} w i a b) := by
  rw [residual_eq]
  obtain ⟨c,hc⟩ := curl_linear.{u} w i a b
  rw [hc]
  exact (A_smooth _ _ _ _).sub (combo_smooth _)

def signedZ (a b c e : Slot) : Field.{u} :=
  fun R p => Connection.sign c * R.Z (a,b) p c e

end Curvature.Registration.Prefix.Slots
