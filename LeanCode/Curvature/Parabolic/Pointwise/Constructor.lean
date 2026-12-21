import Curvature.Parabolic.Pointwise.Basic

/-!
# Compatibility of successive Banach derivatives

It is enough to compare the time-zero order of the jets, that
is, the original paths at every time. Bounded inclusions commute
with all successive derivatives on the closed interval.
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


namespace Family

def ofPaths (hab : a < b) (ho : IsOpen P) (V : ∀ _l j : ℕ, E → C(Icc a b, H (j:ℝ)))
    (hs : ∀ l j, ContDiffOn ℝ ∞ (V l j) P)
    (hc : ∀ i j (h : i ≤ j) p, p ∈ P → ∀ t, orderMap h (V 0 j p t) = V 0 i p t)
    (hd : ∀ l j p, p ∈ P → ∀ t : Icc a b,
      HasDerivWithinAt (extend hab.le (V l j p)) (V (l+1) j p t) (Icc a b) t) :
    Family hab P where
  open_set := ho
  V := V
  smooth := hs
  deriv := hd
  common := by
    intro l i j h p hp
    induction l with
    | zero => exact hc i j h p hp
    | succ l ih =>
      intro t
      have hh := (orderMap h).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (hd l j p hp t)
      have he : orderMap h ∘ (extend hab.le (V l j p)) = extend hab.le (V l i p) :=
        funext fun _ => ih _
      rw [he] at hh
      exact (hh.derivWithin (uniqueDiffOn_Icc hab _ t.property)).symm.trans
        ((hd l i p hp t).derivWithin (uniqueDiffOn_Icc hab _ t.property))

def ofJet (hab : a < b) (ho : IsOpen P) (V : ∀ _l j : ℕ, E → C(Icc a b, H (j:ℝ)))
    (hs : ∀ l j, ContDiffOn ℝ ∞ (V l j) P)
    (hc : ∀ i j (h : i ≤ j) p, p ∈ P → ∀ t, orderMap h (V 0 j p t) = V 0 i p t)
    (hd : ∀ j p, p ∈ P → Time.IsJet (Icc a b) ⊤ (extend hab.le (V 0 j p))
      (fun l => extend hab.le (V l j p))) :
    Family hab P :=
  ofPaths hab ho V hs hc fun l j p hp t => by
    have hh := (hd j p hp).derivative l (by simp) _ t.property
    rw [CurveIntegral.extend_coe] at hh
    exact hh

variable (F : Family hab P) {p : E}

theorem increment (hp : p ∈ P) (l j : ℕ) (s t : Icc a b) :
    F.V l j p t - F.V l j p s = CurveIntegral.integralCLM hab.le s t (F.V (l+1) j p) :=
  CurveIntegral.sub_eq_integral hab.le (F.deriv l j p hp) s t

theorem derivative_of_increment {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {U W : C(Icc a b,Y)}
    (h : ∀ s t : Icc a b, U t - U s = CurveIntegral.integralCLM hab.le s t W)
    (t : Icc a b) : HasDerivWithinAt (extend hab.le U) (W t) (Icc a b) t := by
  let G := extend hab.le (CurveIntegral.primitive hab.le t W)
  have he : extend hab.le U = fun y => G y + U t := by
    funext y
    exact sub_eq_iff_eq_add.mp (h t _)
  rw [he]
  exact (CurveIntegral.primitive_hasDerivWithinAt hab.le t W t).add_const (U t)

end Family
end Curvature.Parabolic.Pointwise
