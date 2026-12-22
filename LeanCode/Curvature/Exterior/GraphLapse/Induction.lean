import Curvature.Exterior.GraphLapse.Differentiated
import Curvature.Exterior.GraphLapse.Levels
import Curvature.Exterior.GraphJets.Step

/-!
# Elliptic induction for the lapse defect

For `st:fd094-1:graph-lapse` work with a general equation whose
potential has a small factor δ. At the initial step the value bound
suffices. Each later step uses one highest derivative in L⁶ and
pointwise estimates at all lower orders on the current ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Interior (Space O μ J)
open GraphJets (word word_smooth word_bound bounded)
open Extension.Ball.Density (D₂)
open Extension.Classical (holderNorm)
open Optical.JetProducts (jet nonneg value term mono)
open Einstein (Mat)

structure Problem (q : ℕ) (L δ : ℝ) (a : Space → Mat 3) (b : Space → Space)
    (F w : Space → ℝ) : Prop where
  matrix : ContDiffOn ℝ ∞ a (O (1/4))
  drift : ContDiffOn ℝ ∞ b (O (1/4))
  potential : ContDiffOn ℝ ∞ F (O (1/4))
  solution : ContDiffOn ℝ ∞ w (O (1/4))
  equation : ∀ z ∈ O (1/4), J a b w z = F z * (1+w z)
  small : ∀ z ∈ O (1/4), ‖a z - 1‖ ≤ Elliptic.CZ.Localization.ε 6 (1/2) 2
  coefficients : ∀ z ∈ O (1/4), jet q a z ≤ L ∧ jet q b z ≤ L ∧ jet q F z ≤ L*δ

structure Level (q : ℕ) (w : Space → ℝ) (δ K : ℝ) : Prop where
  low : ∀ z ∈ O (radius q), jet q w z ≤ K*δ
  high : 1 ≤ q → MemLp (iteratedFDeriv ℝ (q+1) w) 6 (μ (radius q)) ∧
    (eLpNorm (iteratedFDeriv ℝ (q+1) w) 6 (μ (radius q))).toReal ≤ K*δ

variable {q k : ℕ} {L K δ : ℝ} {a : Space → Mat 3} {b : Space → Space}
    {F w : Space → ℝ}

theorem Problem.lower (h : Problem q L δ a b F w) (hk : k ≤ q) : Problem k L δ a b F w := by
  refine ⟨h.matrix,h.drift,h.potential,h.solution,h.equation,h.small,fun z hz => ?_⟩
  obtain ⟨ha,hb,hf⟩ := h.coefficients z hz
  exact ⟨(mono hk).trans ha,(mono hk).trans hb,(mono hk).trans hf⟩

theorem Level.initial (hw : ∀ z ∈ O (1/4), |w z| ≤ K*δ) : Level 0 w δ K := by
  refine ⟨?_,fun h => by omega⟩
  rw [radius_zero]
  intro z hz
  refine Optical.JetProducts.jet_le fun j hj => ?_
  rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
  exact hw z hz

theorem Problem.source (h : Problem q L δ a b F w)
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : δ ∈ Icc (0:ℝ) 1) (hw : Level q w δ K)
    (σ : Fin q → Fin 3) :
    MemLp (J a b (word σ w)) 6 (μ (radius q)) ∧
    (eLpNorm (J a b (word σ w)) 6 (μ (radius q))).toReal ≤
      sourceCost q L K * (8+K) * δ := by
  have hr : radius q ∈ Ioc (0:ℝ) 1 := ⟨radius_pos _,radius_le_one _⟩
  have hc := (operator_smooth h.matrix h.drift
    (word_smooth isOpen_ball h.solution σ)).continuousOn.mono (outer_subset q)
  have hd := sourceCost_pos q hL hK
  rcases Nat.eq_zero_or_pos q with rfl|hq
  · have hh (z) (hz : z ∈ O (radius 0)) :
        ‖J a b (word σ w) z‖ ≤ sourceCost 0 L K * δ := by
      have hy := outer_subset _ hz
      have hl := (value.trans (hw.low z hz)).trans
        (mul_le_of_le_one_right (zero_le_one.trans hK) hδ.2)
      rw [word,List.ofFn_zero,Sobolev.directional,h.equation _ hy,norm_mul]
      have h₁ := (norm_add_le (1:ℝ) (w z)).trans (add_le_add (norm_one.le) hl)
      refine (mul_le_mul (value.trans (h.coefficients z hy).2.2) h₁ (norm_nonneg _)
        (mul_nonneg (zero_le_one.trans hL) hδ.1)).trans ?_
      rw [sourceCost,pow_zero,one_mul,mul_right_comm L δ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hL)) hδ.1
    obtain ⟨hm,hb⟩ := bounded hr (Or.inl rfl) hc hh
    rw [ENNReal.ofReal_ofNat] at hm hb
    refine ⟨hm,hb.trans ?_⟩
    rw [← mul_assoc,mul_comm (8:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one.trans hK)) hd.le) hδ.1
  obtain ⟨hm,hb⟩ := hw.high hq
  refine integrability hr hd.le hδ.1 hc hm hb (fun z hz => ?_)
  have hy := outer_subset _ hz
  obtain ⟨ha,hb',hF⟩ := h.coefficients z hy
  exact differentiated hq hL hK hδ h.matrix h.drift h.potential h.solution h.equation
    hy ha hb' hF (hw.low z hz) σ

theorem interior (q : ℕ) (hL : 1 ≤ L) (hK : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {δ : ℝ} {a : Space → Mat 3} {b : Space → Space}
      {F w : Space → ℝ}, δ ∈ Icc (0:ℝ) 1 → Problem q L δ a b F w → Level q w δ K →
      ∀ σ : Fin q → Fin 3,
        eLpNorm (D₂ (word σ w)) 6 (μ (radius (q+1))) ≤ ENNReal.ofReal (B*δ) ∧
        holderNorm (O (radius (q+1))) 1 (1/2) (word σ w) ≤ ENNReal.ofReal (B*δ) := by
  obtain ⟨E,hE,he⟩ := Interior.estimate (radius_pos (q+1)) (radius_succ_lt q)
    (Or.inl rfl) (zero_le_one.trans hL)
  norm_num only [ENNReal.ofReal_ofNat,show (1-3/6:ℝ) = 1/2 by norm_num] at he
  let D := sourceCost q L K * (8+K) + 8*K
  refine ⟨max 1 (E*D),le_max_left _ _,?_⟩
  intro δ a b F w hδ h hw σ
  have hv := h.solution.mono (outer_subset q)
  have hs := word_smooth isOpen_ball hv σ
  obtain ⟨hu,hu'⟩ := bounded ⟨radius_pos q,radius_le_one q⟩ (Or.inl rfl) hs.continuousOn
    (fun z hz => (word_bound isOpen_ball hv hz σ).trans ((term le_rfl).trans (hw.low z hz)))
  rw [ENNReal.ofReal_ofNat] at hu hu'
  obtain ⟨hj,hj'⟩ := h.source hL hK hδ hw σ
  have hh := he a b _ hs (fun z hz => h.small z (outer_subset _ hz))
    (fun z hz => value.trans (h.coefficients z (outer_subset _ hz)).2.1) hu hj
  have hd : Interior.W (radius q) 6 a b (word σ w) ≤ D*δ := by
    unfold Interior.W Interior.U D
    rw [ENNReal.ofReal_ofNat,add_mul,mul_assoc (8:ℝ)]
    exact add_le_add hj' hu'
  have hu'' : E * Interior.W (radius q) 6 a b (word σ w) ≤ max 1 (E*D)*δ := by
    refine (mul_le_mul_of_nonneg_left hd hE.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.1
  have hres := hh.trans (ENNReal.ofReal_le_ofReal hu'')
  exact ⟨le_self_add.trans (le_self_add.trans hres),le_add_self.trans hres⟩

end Curvature.Exterior.GraphLapse
