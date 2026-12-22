import Curvature.Exterior.PhaseValue.Phase
import Curvature.Exterior.PhaseValue.Composition
import Curvature.Exterior.Normalized.Momentum

/-!
# Phase value at fixed spatial coordinates

Lemma 70.31 (`st:fd094-2:phase-value`). All times use the same angular
chart. The argument integrates at the physical position RY, accounting
for the factor 1/R in the rescaled momentum bound. The constant is
chosen before the metric, scale, time, angular chart and phase.
-/

open Filter Metric Set
noncomputable section

namespace Curvature.Exterior.PhaseValue

open RoundJets (W Index omega)
open Momentum (domain defect)
open ScaledPhase (Pair D M)
open Optical.JetProducts (jet)

theorem estimate (m : ℕ) {L : ℝ} (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ R R₀ S : ℝ} (d : ScaledPhase Λ R R₀ S) (c : Index),
      R₀ < R/2 → ∀ ε ∈ Icc (0:ℝ) 1,
      (∀ s ∈ d.J, ∀ z : Pair, z.fst ∈ D → z.snd ∈ M →
        jet m (fun u : Pair => d.symbol s u - ‖u.snd‖) z ≤ L * ε) →
      (∀ s ∈ d.J, ∀ w ∈ domain, ‖defect d c s w‖ ≤ 1/4 ∧
        jet m (defect d c s) w ≤ L * ε / R) →
      ∀ t ∈ Icc (0:ℝ) S, ∀ w ∈ domain, jet m (ρ d c t) w ≤ C * ε := by
  obtain ⟨K,hK,hm⟩ := Normalized.momentum m hl
  obtain ⟨A,hA,hn⟩ := Normalized.norm_defect m hl
  have hc := factor_pos m hl hK hA
  refine ⟨_,hc,?_⟩
  intro Λ R R₀ S d c hR ε he hs hq t ht w hw
  refine phase d c hR (mul_nonneg hc.le he.1) hw (fun r hr => ?_) ht
  have hi := d.unscaled_time (Ioo_subset_Icc_self hr)
  obtain ⟨h₁,h₂⟩ := hq _ hi w hw
  obtain ⟨hp,hM,hj⟩ := hm (c := c) (w := w) hi hw.2 he h₁ h₂
  have hz := hn (c := c) (w := w) hi hw.2 he h₁ h₂
  simp only [norm_eq_of_mem_sphere] at hz
  exact compose hi hw.1 he.1 hK hA (hs _ hi) hp hM hj hz

end Curvature.Exterior.PhaseValue
