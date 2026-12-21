import Curvature.Parabolic.Composition.Jet
import Curvature.Parabolic.Fourier.Components.Physical
import Curvature.Parabolic.ContinuousPrimitive
import Curvature.Analysis.TimeDerivative

/-!
# Smooth parameter families of Sobolev paths

For Lemma 20.13 (`st:fd022-1:graph-pointwise`), use actual
continuous curves on the closed interval. Total representatives
in time are evaluated by clamping. The order compatibility of all
time jets follows from that of the initial paths.
-/

open Set Filter MeasureTheory
open scoped Real Topology ContDiff BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic.Pointwise
open Sobolev (Domain Hs axis directional)
open CurveIntegral (extend)

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {hab : a < b} {P : Set E}


abbrev Plane := Domain 2
abbrev Point (E : Type*) := E × ℝ × Plane

def strip (a b : ℝ) (P : Set E) : Set (Point E) :=
  P ×ˢ Icc a b ×ˢ univ

def core (a b : ℝ) (P : Set E) : Set (Point E) :=
  P ×ˢ Ioo a b ×ˢ univ

def orderMap {i j : ℕ} (h : i ≤ j) : H (j:ℝ) →L[ℝ] H (i:ℝ) :=
  realLower (Nat.cast_le.mpr h) 2 ℝ

structure Family (hab : a < b) (P : Set E) where
  open_set : IsOpen P
  V : ∀ _l j : ℕ, E → C(Icc a b, H (j:ℝ))
  smooth : ∀ l j, ContDiffOn ℝ ∞ (V l j) P
  common : ∀ l i j (h : i ≤ j) p, p ∈ P → ∀ t, orderMap h (V l j p t) = V l i p t
  deriv : ∀ l j p, p ∈ P → ∀ t : Icc a b,
    HasDerivWithinAt (extend hab.le (V l j p)) (V (l+1) j p t) (Icc a b) t

namespace Family
variable (F : Family hab P) {p : E} {t : ℝ}


def sectionAt (l j : ℕ) (p : E) := extend hab.le (F.V l j p)
def value (x : Point E) := Hs.realRepresentative (F.sectionAt 0 2 x.1 x.2.1) x.2.2
def timeValue (l : ℕ) (x : Point E) := Hs.realRepresentative (F.sectionAt l 2 x.1 x.2.1) x.2.2

@[simp] theorem sectionAt_coe (l j : ℕ) (p : E) (u : Icc a b) :
    F.sectionAt l j p u = F.V l j p u := CurveIntegral.extend_coe ..

theorem order (l : ℕ) {i j : ℕ} (h : i ≤ j) (hp : p ∈ P) (t : ℝ) :
    orderMap h (F.sectionAt l j p t) = F.sectionAt l i p t :=
  F.common l i j h p hp _

theorem at_order (l : ℕ) {j : ℕ} (hj : 2 ≤ j) (hp : p ∈ P) (t : ℝ) :
    (fun y => F.timeValue l (p,t,y)) = Hs.realRepresentative (F.sectionAt l j p t) := by
  change Hs.realRepresentative (F.sectionAt l 2 p t) = _
  rw [← F.order l hj hp t,orderMap,realLower_value (by norm_num)]

theorem eval (l : ℕ) {j : ℕ} (hj : 2 ≤ j) (hp : p ∈ P) (t : Icc a b) (y : Plane) :
    F.timeValue l (p,t.val,y) = Hs.realRepresentative (F.V l j p t) y := by
  have he := F.at_order l hj hp t
  rw [sectionAt_coe] at he
  exact congrFun he y

theorem section_continuous (l j : ℕ) (p : E) : Continuous (F.sectionAt l j p) :=
  CurveIntegral.continuous_extend _ _

theorem section_derivative (l j : ℕ) (hp : p ∈ P) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (F.sectionAt l j p) (F.sectionAt (l+1) j p t) (Icc a b) t := by
  have hh := F.deriv l j p hp ⟨t,ht⟩
  rw [show F.sectionAt (l+1) j p t = F.V (l+1) j p ⟨t,ht⟩ from F.sectionAt_coe _ _ p ⟨t,ht⟩]
  exact hh

theorem section_jet (j : ℕ) (hp : p ∈ P) :
    Time.IsJet (Icc a b) ⊤ (F.sectionAt 0 j p) (fun l => F.sectionAt l j p) :=
  ⟨fun _ _ => rfl,fun l _ => (F.section_continuous l j p).continuousOn,
    fun l _ _ ht => F.section_derivative l j hp ht⟩

include F in
theorem unique : UniqueDiffOn ℝ (strip a b P) :=
  F.open_set.uniqueDiffOn.prod ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ)

include F in
theorem core_open : IsOpen (core a b P) :=
  F.open_set.prod (isOpen_Ioo.prod isOpen_univ)

theorem time_ae (hp : p ∈ P) (ht : t ∈ Icc a b) (l j : ℕ) :
    (fun y => F.timeValue l (p,t,y)) =ᵐ[volume]
      Hs.realPhysical (Nat.cast_nonneg j) (F.V l j p ⟨t,ht⟩) := by
  let k := max 2 j
  have h₀ : 2 ≤ k := le_max_left _ _
  have h₁ : j ≤ k := le_max_right _ _
  rw [F.at_order l h₀ hp,show F.sectionAt l k p t = F.V l k p ⟨t,ht⟩ from F.sectionAt_coe _ _ p ⟨t,ht⟩,
    ← F.common l j k h₁ p hp ⟨t,ht⟩,orderMap,lower_physical]
  exact Hs.realRepresentative_ae (by norm_num; exact_mod_cast (show 1 < k from h₀)) _ _

end Family
end Curvature.Parabolic.Pointwise
