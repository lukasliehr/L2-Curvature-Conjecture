import Curvature.Exterior.GraphLapse.Induction

/-!
# Lapse regularity through a prescribed finite order

In `st:fd094-1:graph-lapse` one common order cap suffices throughout
the induction. At order zero the prescribed height bound on the lapse
is used directly, with no derivative hypothesis on the smaller ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Interior (Space O μ J)
open GraphJets (word word_smooth word_bound collect_holder collect_top holderCost)
open Extension.Classical (holderNorm)
open Optical.JetProducts (jet)

variable {q : ℕ} {L K δ : ℝ} {a : Space → Einstein.Mat 3} {b : Space → Space}
    {F w : Space → ℝ}

theorem advance (q : ℕ) (hL : 1 ≤ L) (hK : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {δ : ℝ} {a : Space → Einstein.Mat 3} {b : Space → Space}
      {F w : Space → ℝ}, δ ∈ Icc (0:ℝ) 1 → Problem q L δ a b F w → Level q w δ K →
        Level (q+1) w δ B := by
  obtain ⟨E,hE,H⟩ := interior q hL hK
  let R := holderCost q * max E K
  let B := max 1 (max (3^(q+1)*R) (3^(q+2)*E))
  have hc : 3^(q+1)*R ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hd : 3^(q+2)*E ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,le_max_left _ _,?_⟩
  intro δ a b F w hδ h hw
  have he := hδ.1
  have hv := h.solution.mono (outer_subset (q+1))
  have hi := H hδ h hw
  have hR : 0 ≤ R := mul_nonneg (GraphJets.holderCost_pos q).le
    ((zero_le_one.trans hE).trans (le_max_left _ _))
  have hh : holderNorm (O (radius (q+1))) (q+1) (1/2) w ≤ ENNReal.ofReal (R*δ) := by
    unfold R
    rw [mul_assoc]
    exact collect_holder (q := q) hv (mul_nonneg ((zero_le_one.trans hE).trans (le_max_left _ _)) he)
      (fun σ => (hi σ).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_left _ _) he))) (fun z hz => (hw.low z (nested (Nat.le_succ q) hz)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) he))
  obtain ⟨hm,hx⟩ := collect_top hv (mul_nonneg (zero_le_one.trans hE) he)
    (q := q) (fun σ => (hi σ).1)
  refine ⟨fun z hz => ?_,fun _ => ⟨hm,?_⟩⟩
  · refine (GraphJets.jet_of_holder hv (mul_nonneg hR he) hh hz).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc he
  · rw [← mul_assoc] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right hd he)

theorem iterate (m : ℕ) (hL : 1 ≤ L) (hK : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {δ : ℝ} {a : Space → Einstein.Mat 3} {b : Space → Space}
      {F w : Space → ℝ}, δ ∈ Icc (0:ℝ) 1 → Problem m L δ a b F w →
      (∀ z ∈ O (1/4), |w z| ≤ K*δ) → Level m w δ B := by
  induction m with
  | zero => exact ⟨K,hK,fun {_ _ _ _ _} _ _ hw => Level.initial hw⟩
  | succ m ih =>
    obtain ⟨P,hP,hp⟩ := ih
    obtain ⟨B,hB,hb⟩ := advance m hL hP
    refine ⟨B,hB,?_⟩
    intro δ a b F w hδ h hw
    have hl := h.lower (Nat.le_succ m)
    exact hb hδ hl (hp hδ hl hw)

end Curvature.Exterior.GraphLapse
