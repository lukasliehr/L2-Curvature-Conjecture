import Curvature.Exterior.GraphJets.Start
import Curvature.Exterior.GraphJets.Collect

/-!
# Closing an order of the graph estimates

At each order of `st:fd094-1:graph-jets`, the differentiated sources
are measured on the entire current ball. Higher differentiation only
takes place in the smaller ball. All constants are chosen before the
amplitude, so the argument also applies when that amplitude is zero.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphJets

open Interior (Space O μ J)
open Extension.Classical (holderNorm)
open Optical.JetProducts (jet)

structure Regularity (q : ℕ) (g : Space → ℝ) (b K : ℝ) : Prop extends Level q g b K where
  holder : holderNorm (O (radius q)) q (1/2) g ≤ ENNReal.ofReal (K*b)

theorem advance (q : ℕ) (K D : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {p : Parameters} {η τ M H t : ℝ} {f : Fields}
      {j : ℕ} {c : Space} {C : ℕ → ℝ} {Y : ℝ × Space → Space}
      {d : Comparison p η f j c τ M C}, Buffered d H Y → t ∈ Icc 0 (width f j) →
      (∀ z ∈ O (radius q), jet q (u d Y t) z ≤ K * f.enlarged η j) →
      (∀ σ : Fin q → Fin 3,
        MemLp (J (A d Y t) 0 (word σ (u d Y t))) 6 (μ (radius q)) ∧
        (eLpNorm (J (A d Y t) 0 (word σ (u d Y t))) 6 (μ (radius q))).toReal ≤
          D * f.enlarged η j) →
      Regularity (q+1) (u d Y t) (f.enlarged η j) B := by
  obtain ⟨E,hE,H⟩ := word_step q K D
  let L := holderCost q * max E K
  let B := max 1 (max L (max (3^(q+1)*L) (3^(q+2)*E)))
  have hb : L ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hc : 3^(q+1)*L ≤ B :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hd : 3^(q+2)*E ≤ B :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨B,le_max_left _ _,?_⟩
  intro p η τ M H₀ t f j c C Y d h ht hu hs
  let b := f.enlarged η j
  have he : 0 ≤ b := (sizes h).1.trans (sizes h).2.1
  have hv := (u_smooth h ht).mono (outer_subset q)
  have hv' := (u_smooth h ht).mono (outer_subset (q+1))
  have hi := H he hv (fun _ hz => A_close h ht (outer_subset q hz)) hu hs
  have hL : 0 ≤ L := mul_nonneg (holderCost_pos q).le
    ((zero_le_one.trans hE).trans (le_max_left _ _))
  have hh : holderNorm (O (radius (q+1))) (q+1) (1/2) (u d Y t) ≤ ENNReal.ofReal (L*b) := by
    unfold L
    rw [mul_assoc]
    exact collect_holder (q := q) hv' (mul_nonneg ((zero_le_one.trans hE).trans (le_max_left _ _)) he)
      (fun σ => (hi σ).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_left _ _) he))) (fun z hz => (hu z (nested (Nat.le_succ q) hz)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) he))
  obtain ⟨hm,hx⟩ := collect_top hv' (mul_nonneg (zero_le_one.trans hE) he)
    (q := q) (fun σ => (hi σ).1)
  refine ⟨⟨fun z hz => ?_,hm,?_⟩,hh.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hb he))⟩
  · refine (jet_of_holder hv' (mul_nonneg hL he) hh hz).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc he
  · rw [← mul_assoc] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right hd he)

end Curvature.Exterior.GraphJets
