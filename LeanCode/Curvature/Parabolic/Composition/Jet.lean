import Curvature.Parabolic.Composition.Jet.Hessian

/-!
# Height and slope in one Sobolev array

Lemma 20.9 (`sc:parabolic:composition`), final assertion. The
variants with a specified source order avoid casts when the indices
are the numerals 3 and 5, and allow all higher orders as well.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Complexified Hs Domain weight weight_pos axis)
open Sobolev.Complexified (realPart embed ofPair)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


variable {s t : ℝ}

def jetOf (h : s+1 ≤ t) : H t →L[ℝ] Hs.realSpace s 2 (Domain 3) :=
  (jet s).toContinuousLinearMap.comp (realLower h 2 ℝ)

theorem jetOf_bound (h : s+1 ≤ t) (u : H t) :
    ‖jetOf h u‖ ≤ ‖u‖ := by
  change ‖jet s (realLower h 2 ℝ u)‖ ≤ ‖u‖
  rw [jet_norm]
  exact realLower_norm _ _

theorem jetOf_norm (h : s+1 = t) (u : H t) :
    ‖jetOf h.le u‖ = ‖u‖ := by
  change ‖jet s (realLower h.le 2 ℝ u)‖ = _
  rw [jet_norm,realLower_norm_eq _ le_rfl h,realLower_self]

theorem jetOf_value (hs : 1 < s) (h : s+1 ≤ t) (u : H t) (x : Domain 2) :
    Hs.realRepresentative (jetOf h u) x 0 = Hs.realRepresentative u x ∧
    ∀ i : Fin 2, Hs.realRepresentative (jetOf h u) x i.succ =
      fderiv ℝ (Hs.realRepresentative u) x (axis i) := by
  have he := jet_value hs (realLower h 2 ℝ u) x
  rw [realLower_value (by norm_num; linarith) h] at he
  exact he

theorem jetOf_sup (hs : 2 ≤ s) (h : s+1 ≤ t) (u : H t) (x : Domain 2) :
    ‖Hs.realRepresentative (jetOf h u) x‖ ≤ CS * ‖realLower (by linarith : 3 ≤ t) 2 ℝ u‖ := by
  have he := jet_sup hs (realLower h 2 ℝ u) x
  rw [realLower_trans] at he
  exact he

theorem jetOf_lower {r v : ℝ} (hr : r ≤ s) (hv : v ≤ t)
    (h : s+1 ≤ t) (h' : r+1 ≤ v) (u : H t) :
    realLower hr 2 (Domain 3) (jetOf h u) = jetOf h' (realLower hv 2 ℝ u) := by
  change realLower hr 2 (Domain 3) (jet s (realLower h 2 ℝ u)) =
    jet r (realLower h' _ _ (realLower hv _ _ u))
  rw [jet_lower,realLower_trans,realLower_trans]

end Curvature.Parabolic
