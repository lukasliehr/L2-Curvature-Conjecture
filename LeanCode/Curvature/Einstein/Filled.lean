import Curvature.Einstein.Filled.Member

/-!
# Uniform smooth wave packets for filled data

Part 5, Theorem 27.57 (`st:a15-wave:filled`). The time and low
constant are chosen using only Λ, M and B₂. The high-order bound
function is also fixed at this stage and receives just B_q at use.
A packet works on every open set satisfying the vacuum constraints,
so the family does not have to choose its constraint sets first.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Filled

open CanonicalSlab (initial initialMetric initialVelocity)
open Iteration (size)

variable {Λ M B₂ : ℝ}

private theorem cap_control {B : ℕ → ℝ} {D : ℝ}
    (hd : 0 < D) (hi : ∀ h k, Datum Λ h k →
      InitialControl h k (D * (1 + N h k)^2 * N h k))
    {h k : ConstraintFields.Field} (d : Data Λ M B h k) (he : B 2 = B₂) :
    InitialControl h k (D * (1 + (M+B₂))^2 * N h k) := by
  have hn := N_nonneg h k
  exact (hi h k d.low).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (d.N_le he) _) _) hd.le) hn)

theorem packet_constants (hΛ : 1 ≤ Λ) (hM : 0 ≤ M) (hB : 0 ≤ B₂) :
    ∃ (a C : ℝ) (S : ℕ → ℝ → ℝ → ℝ), 0 < a ∧ 2*a ≤ 1 ∧ 0 < C ∧
    ∀ B : ℕ → ℝ, B 2 = B₂ → ∀ h k, Data Λ M B h k →
      ∃ g, Packet hΛ a (C * N h k) (fun i j => S i j (B (required i j))) h k g := by
  obtain ⟨D,hd⟩ := costs hΛ
  obtain ⟨D₀,hD₀,h₀⟩ := initial_state hΛ
  let n := D 2 * (1+B₂)^2 * B₂
  have hn : 0 ≤ n := mul_nonneg (mul_nonneg (hd.1 _).le (sq_nonneg _)) hB
  obtain ⟨T,L,c,hT,hs,hL,hc,hslab⟩ := CanonicalSlab.canonical_slab hΛ hn
  obtain ⟨P,hP,hE⟩ := EndWaves.Transfer.multiplier_energy hΛ hL
  let A := D₀ * (1 + (M+B₂))^2
  have ha : 0 < A := by unfold A; positivity
  have hp := Low.totalFactor_pos Λ hL hP
  have hc₀ := hc 0 2
  refine ⟨T/2,Low.totalFactor Λ L P * (1+c 0 2) * A,highCost D c B₂,
    by linarith,by linarith,by positivity,?_⟩
  intro B he h k d
  have hm := cap_control hD₀ h₀ d he
  have hb : size 2 (initial h k) ≤ n := by
    have H := (d.estimate hd he (le_refl 2)).2
    rwa [he] at H
  obtain ⟨G,U,hu,hdata,hv⟩ := hslab h k d.patch d.bounds hm.decay
    (d.all_orders hd) hb
  exact ⟨Iteration.metricField G,Half.packet hT hu d hd he hc hΛ hL hs hm hP hE hdata hv⟩

universe u

/-- Selection works also for an empty family, zero bounds, and arbitrarily
many different open constraint sets, including the whole space. The
argument in fact works for budgets in any order. -/
theorem filled (hΛ : 1 ≤ Λ) (hM : 0 ≤ M) (hB : 0 ≤ B₂) :
    ∃ (a C : ℝ) (S : ℕ → ℝ → ℝ → ℝ), 0 < a ∧ 2*a ≤ 1 ∧ 0 < C ∧
    ∀ (A : Type u) (B : ℕ → ℝ), B 2 = B₂ →
    ∀ h k : A → ConstraintFields.Field, (∀ α, Data Λ M B (h α) (k α)) →
      ∃ g : A → X → Sym 4, ∀ α, N (h α) (k α) ≤ M+B₂ ∧
        Packet hΛ a (C * N (h α) (k α)) (fun i j => S i j (B (required i j)))
          (h α) (k α) (g α) := by
  obtain ⟨a,C,S,ha,hs,hc,H⟩ := packet_constants hΛ hM hB
  refine ⟨a,C,S,ha,hs,hc,fun A B he h k d => ?_⟩
  choose g hg using fun α => H B he (h α) (k α) (d α)
  exact ⟨g,fun α => ⟨(d α).N_le he,hg α⟩⟩

end Curvature.Einstein.Filled
