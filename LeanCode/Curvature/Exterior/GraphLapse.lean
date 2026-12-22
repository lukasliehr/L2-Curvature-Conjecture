import Curvature.Exterior.Coefficients.Scales
import Curvature.Exterior.GraphFields
import Curvature.Exterior.GraphLapse.Coefficients
import Curvature.Exterior.GraphLapse.Equation
import Curvature.Exterior.GraphLapse.Iteration

/-!
# Lapse derivatives on a maximal graph

Lemma 70.17 (`st:fd094-1:graph-lapse`). The small parameter for the
lapse is η²/R. The two factors of the second form give this same
scale in every derivative of the potential. All constants are chosen
before the chart, the dyadic radius and the time.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Interior (Space O)
open Optical.JetProducts (jet)
open Initial.Annulus (cNorm)

variable {K τ L L₁ : ℝ}

theorem problem (m : ℕ) (hK : 1 ≤ K) (hτ : 0 < τ) (hL : 1 ≤ L) (H : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {p : Parameters} {η M t : ℝ} {f : Fields} {j : ℕ} {c : Space}
      {C : ℕ → ℝ} {Y : Trajectory.Field} (d : Comparison p η f j c τ M C),
      Buffered d H Y → p.K ≤ K → t ∈ Icc 0 (width f j) → (∀ i ≤ m+4, C i ≤ L) →
      Problem m D (η^2 / Exterior.radius j)
        (A (d.graphMetric Y t)) (B (d.graphMetric Y t))
        (W (d.graphMetric Y t) (d.graphSecond Y t)) (fun w => d.graphLapse Y t w - 1) := by
  obtain ⟨P,hP,hp⟩ := GraphFields.jets (m+1) H hL hτ
  obtain ⟨Q,hQ,hq⟩ := coefficients m (zero_le_one.trans hP)
  have he : Q ≤ Q * (K+1)^2 :=
    le_mul_of_one_le_right (zero_le_one.trans hQ) (one_le_pow₀ (by linarith))
  refine ⟨_,hQ.trans he,?_⟩
  intro p η M t f j c C Y d h hk ht hc
  have hi : O (1/4) ⊆ O (3/8) := ball_subset_ball (by norm_num)
  have hg := (GraphJets.induced_smooth h ht).mono hi
  have hs := (GraphFields.Second.graph_smooth h ht).mono hi
  have hpos := fun x (hx : x ∈ O (1/4)) => h.spacelike t ht x (hi hx)
  have hh := hp d h ht (fun i hi => hc i (by omega))
  obtain ⟨ha,hb,hb'⟩ := GraphJets.sizes h
  refine ⟨smooth_A hg hpos,smooth_B isOpen_ball hg hpos,smooth_W hg hs hpos,
    ((d.graphLapse_smooth h.inverse ht).mono hi).sub contDiffOn_const,?_,?_,?_⟩
  · intro z hz
    rw [equation h ht (hi hz),add_comm (1:ℝ),sub_add_cancel]
  · intro z hz
    exact (h.close t ht z (hi hz)).trans (min_le_left _ _)
  · intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := hq isOpen_ball hg hs hpos hz (h.bounds _ ht _ (hi hz))
      ⟨ha.trans hb,hb'⟩ (hh.metric _ hz) (hh.second _ hz)
    refine ⟨h₁.trans he,h₂.trans he,h₃.trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Coefficients.enlarged_sq d.input j).trans ?_)
      (zero_le_one.trans hQ)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [p.size]) (by linarith) 2)
      (Coefficients.delta_mem d.input j).1

theorem estimate (m : ℕ) (hK : 1 ≤ K) (hτ : 0 < τ) (hL : 1 ≤ L) (H : ℝ) (h₁ : 0 ≤ L₁) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {p : Parameters} {η M t : ℝ} {f : Fields} {j : ℕ} {c : Space}
      {C : ℕ → ℝ} {Y : Trajectory.Field} (d : Comparison p η f j c τ M C),
      Buffered d H Y → p.K ≤ K →
      (∀ r ∈ Icc 0 (width f j), ∀ z ∈ O (1/4),
        |d.graphLapse Y r z - 1| ≤ L₁ * (η^2 / Exterior.radius j)) →
      t ∈ Icc 0 (width f j) → (∀ i ≤ m+4, C i ≤ L) →
      ∀ z ∈ O (1/8), jet m (fun u => d.graphLapse Y t u - 1) z ≤ D * (η^2 / Exterior.radius j) := by
  obtain ⟨P,hP,hp⟩ := problem m hK hτ hL H
  obtain ⟨D,hD,hd⟩ := iterate m hP (by linarith : 1 ≤ 1 + L₁)
  refine ⟨D,hD,?_⟩
  intro p η M t f j c C Y d h hk hn ht hc z hz
  have he := Coefficients.delta_mem d.input j
  have hh := hd he (hp d h hk ht hc) fun x hx =>
    (hn t ht x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) he.1)
  exact hh.low z (eighth_subset m hz)

theorem graph_lapse (m : ℕ) (hK : 1 ≤ K) (hτ : 0 < τ) (hL : 1 ≤ L)
    (H : ℝ) (h₁ : 0 ≤ L₁) :
    ∃ D : ℝ, 0 < D ∧ ∀ {p : Parameters} {η M t : ℝ} {f : Fields} {j : ℕ} {c : Space}
      {C : ℕ → ℝ} {Y : Trajectory.Field} (d : Comparison p η f j c τ M C),
      Buffered d H Y → p.K ≤ K →
      (∀ r ∈ Icc 0 (width f j), ∀ z ∈ O (1/4),
        |d.graphLapse Y r z - 1| ≤ L₁ * (η^2 / Exterior.radius j)) →
      t ∈ Icc 0 (width f j) → (∀ i ≤ m+4, C i ≤ L) →
      cNorm (O (1/8)) m (fun u => d.graphLapse Y t u - 1) ≤
        ENNReal.ofReal (D * (η^2 / Exterior.radius j)) := by
  obtain ⟨P,hP,hp⟩ := estimate m hK hτ hL H h₁
  have hc : 0 < Fintype.card (Weighted.JetIndex m) := Fintype.card_pos_iff.mpr ⟨Weighted.zeroIndex m⟩
  refine ⟨Fintype.card (Weighted.JetIndex m) * P,by positivity,?_⟩
  intro p η M t f j c C Y d h hk hn ht hC
  have hi : O (1/8) ⊆ O (3/8) := ball_subset_ball (by norm_num)
  rw [mul_assoc]
  exact Trajectory.cNorm_of_jet isOpen_ball
    (((d.graphLapse_smooth h.inverse ht).mono hi).sub contDiffOn_const) (hp d h hk hn ht hC)

end Curvature.Exterior.GraphLapse
