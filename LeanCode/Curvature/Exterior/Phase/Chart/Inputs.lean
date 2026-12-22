import Curvature.Exterior.Phase.Chart.Basic

/-!
# Low and high estimates for the phase symbols

In Steps 1 and 2 of `st:a16-exterior:phase`, bound the first
symbol derivatives using the order-two coefficient cap. The
higher-order cap is introduced separately and does not change
the smallness condition.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Exterior.Phase.Chart

open ScaledPhase (Pair)
open Momentum (domain defect)
open RoundJets (W Index)
open Optical.JetProducts (jet nonneg mono)

variable {Λ R R₀ S D₂ D ε : ℝ} {d : ScaledPhase Λ R R₀ S} {i j m : ℕ}

theorem Coefficients.lower (h : Coefficients d j D ε) (hi : i ≤ j) :
    Coefficients d i D ε := by
  intro s hs Y hY
  obtain ⟨ha,hb⟩ := h s hs Y hY
  exact ⟨(add_le_add (mono hi) (mono hi)).trans ha,(mono hi).trans hb⟩

theorem Coefficients.metric (h : Coefficients d j D ε) {s : ℝ} (hs : s ∈ d.J)
    {Y : Angular.Space} (hY : Y ∈ ScaledPhase.D) :
    jet j (fun y => d.h s y - 1) Y ≤ D*ε :=
  (le_add_of_nonneg_right nonneg).trans (h s hs Y hY).1

theorem symbol_bounds (hΛ : 1 ≤ Λ) (hD : 1 ≤ D) (he : ε ∈ Icc (0:ℝ) 1)
    (hc : Coefficients d (m+1) D ε) :
    ∀ s ∈ d.J, ∀ z : Pair, z.fst ∈ ScaledPhase.D → z.snd ∈ ScaledPhase.M →
      jet (m+1) (fun u : Pair => d.symbol s u - ‖u.snd‖) z ≤ symbolCost m hΛ hD * ε ∧
      jet (m+1) (d.symbol s) z ≤ symbolCost m hΛ hD := by
  have hh := ((SymbolJets.estimate (m+1) hΛ hD).choose_spec.2 d).2 ε
    ⟨he.1,he.2.trans hD⟩ (fun s hs Y hY => (hc s hs Y hY).1)
  intro s hs z hy hp
  obtain ⟨hd,hb⟩ := hh _ hs z hy hp
  exact ⟨hd.trans (mul_le_mul_of_nonneg_right (le_max_right ..) he.1),
    hb.trans (le_max_right ..)⟩

theorem symbols (hΛ : 1 ≤ Λ) (hD : 1 ≤ D) (he : ε ∈ Icc (0:ℝ) 1)
    (hc : Coefficients d (m+1) D ε) :
    Momentum.Symbols d m (symbolCost m hΛ hD) ε :=
  PhaseSymbols.symbols (symbol_bounds hΛ hD he hc)

structure Inputs (d : ScaledPhase Λ R R₀ S) (m : ℕ) (A ε : ℝ) : Prop where
  symbol : ∀ s ∈ d.J, ∀ z : Pair, z.fst ∈ ScaledPhase.D → z.snd ∈ ScaledPhase.M →
    jet m (fun u : Pair => d.symbol s u - ‖u.snd‖) z ≤ A*ε
  metric : ∀ s ∈ d.J, ∀ Y ∈ ScaledPhase.D, jet m (fun y => d.h s y - 1) Y ≤ A*ε
  momentum : ∀ c : Index, ∀ s ∈ d.J, ∀ w ∈ domain,
    ‖defect d c s w‖ ≤ 1/4 ∧ jet m (defect d c s) w ≤ A*ε/R

theorem inputs (m : ℕ) (hΛ : 1 ≤ Λ) (h₂ : 1 ≤ D₂) (hD : 1 ≤ D) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {R R₀ S ε : ℝ} (d : ScaledPhase Λ R R₀ S),
      R₀ < R/2 → √Λ/R < 1/16 → ε ∈ Icc (0:ℝ) 1 →
      low hΛ h₂ * (1+4*low hΛ h₂) * ε ≤ 1/8 →
      Coefficients d 2 D₂ ε → Coefficients d (m+1) D ε → Inputs d m A ε := by
  have hL := one_le_low hΛ h₂
  have hH := one_le_symbolCost m hΛ hD
  obtain ⟨Q,hQ,hq⟩ := Momentum.estimate m hL hH
  let A := max D (max (symbolCost m hΛ hD) Q)
  have hd : D ≤ A := le_max_left ..
  have hh : symbolCost m hΛ hD ≤ A := (le_max_left ..).trans (le_max_right ..)
  have hq' : Q ≤ A := (le_max_right ..).trans (le_max_right ..)
  refine ⟨A,hD.trans hd,?_⟩
  intro R R₀ S ε d hR hs he ha hc hc'
  have hl := symbols (m := 1) hΛ h₂ he hc
  have hu := symbols hΛ hD he hc'
  have hm := hq d hR hs he.1 ha fun t ht z hy hp => by
    obtain ⟨h₁,h₂⟩ := hl t ht z hy hp
    exact ⟨h₁,h₂,hu t ht z hy hp⟩
  refine ⟨fun s ht z hy hp => ?_,fun s ht Y hy => ?_,fun c s ht w hw => ?_⟩
  · have h := (symbol_bounds hΛ hD he hc' s ht z hy hp).1
    exact (mono (Nat.le_succ m)).trans
      (h.trans (mul_le_mul_of_nonneg_right hh he.1))
  · exact ((hc'.lower (Nat.le_succ m)).metric ht hy).trans
      (mul_le_mul_of_nonneg_right hd he.1)
  obtain ⟨hsmall,hjet⟩ := hm c s ht w hw.1 hw.2
  have ht' : s ≤ 1 := (d.time_le ht).trans (div_le_self zero_le_one d.scale)
  have hle := Momentum.small_force hL he.1 ha
  refine ⟨hsmall.trans ((mul_le_of_le_one_right
    (mul_nonneg (zero_le_one.trans hL) he.1) ht').trans (hle.trans (by norm_num))),?_⟩
  refine hjet.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hq' he.1)
    (d.time_le ht) ht.1 (mul_nonneg (zero_le_one.trans (hD.trans hd)) he.1)).trans_eq ?_)
  rw [mul_one_div]

end Curvature.Exterior.Phase.Chart
