import Curvature.Exterior.SymbolJets.Scaled

/-!
# Hamiltonian bounds and speed

Lemma 70.27 (`st:fd094-2:symbol-jets`). The jet variables have the
Euclidean square-sum norm on position and momentum. Each time is
held fixed, including both caps. The speed estimate at all nonzero
momenta is independent of the jet hypotheses.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Exterior.SymbolJets

open Einstein (Mat)
open Angular (Space)
open ScaledPhase (Pair)
open Optical.PositiveMaps (Input Output Φ)
open Optical.JetProducts (jet)

set_option synthInstance.maxSize 3072

theorem first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → Output} {z : E} (hw : ContDiffAt ℝ ∞ w z) (m : ℕ) :
    jet m (fun y => (w y).fst.fst) z ≤ jet m w z := by
  let L := WithLp.fstL 2 ℝ (WithLp 2 (ℝ × ℝ)) (WithLp 2 (Space × ℝ))
  exact (fst (L.contDiff.contDiffAt.comp z hw) m).trans (fst hw m)

variable {Λ L : ℝ}

/-- The jet bounds use the coefficient estimates at just one point. -/
theorem pointwise (m : ℕ) (hΛ : 1 ≤ Λ) (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R R₀ S s ε : ℝ} {d : ScaledPhase Λ R R₀ S} {z : Pair},
      s ∈ d.J → ε ∈ Icc (0:ℝ) L → ‖z.snd‖ ∈ Icc (1/2:ℝ) 2 →
      jet m (fun y => d.h s y - 1) z.fst + jet m (fun y => d.a s y - 1) z.fst ≤ L * ε →
      jet m (fun w : Pair => d.symbol s w - ‖w.snd‖) z ≤ C * ε ∧
      jet m (d.symbol s) z ≤ C := by
  have hp := zero_lt_one.trans_le hl
  have hd : 1 ≤ D m Λ L :=
    ((show (1:ℝ) ≤ 1 + 2 by norm_num).trans
      (le_add_of_nonneg_left (norm_nonneg _))).trans (common_bound m Λ hp)
  obtain ⟨K,hK,h⟩ := compare m hΛ hd
  refine ⟨max K (K * B m Λ L), hK.trans_le (le_max_left _ _), ?_⟩
  intro R R₀ S s ε d z hs he hz hj
  have h₁ := actual_smooth hs z
  have h₀ := flat_smooth z
  have hm₁ := actual_mem hs hz
  have hm₀ := flat_mem hΛ hz
  have ha := Optical.PositiveMaps.smooth.contDiffAt
    (Optical.PositiveMaps.opened.mem_nhds (Optical.PositiveMaps.subset hΛ hm₁))
  have hb := Optical.PositiveMaps.smooth.contDiffAt
    (Optical.PositiveMaps.opened.mem_nhds (Optical.PositiveMaps.subset hΛ hm₀))
  obtain ⟨hu,hv⟩ := h h₁ h₀ hm₁ hm₀ (actual_jet hs hp he.2 hz.2 hj)
    ((flat_jet m hz.2).trans (common_bound m Λ hp))
  have hu' := (first (ha.comp z h₁) m).trans hu
  have hv' := (first ((ha.comp z h₁).sub (hb.comp z h₀)) m).trans hv
  simp only [Function.comp_apply,WithLp.sub_fst,actual_value hs,flat_value] at hu' hv'
  refine ⟨hv'.trans ?_,hu'.trans (le_max_left _ _)⟩
  refine (mul_le_mul_of_nonneg_left (difference hs hp he.2 hj) hK.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) he.1

/-- Lemma 70.27. Choose the constant before the scale, the phase and ε. -/
theorem estimate (m : ℕ) (hΛ : 1 ≤ Λ) (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R R₀ S : ℝ} (d : ScaledPhase Λ R R₀ S),
      (∀ s ∈ d.J, ∀ Y P : Space, P ≠ 0 → ‖d.V s Y P‖ ≤ √Λ) ∧
      ∀ ε ∈ Icc (0:ℝ) L,
        (∀ s ∈ d.J, ∀ Y ∈ ScaledPhase.D,
          jet m (fun y => d.h s y - 1) Y + jet m (fun y => d.a s y - 1) Y ≤ L * ε) →
        ∀ s ∈ d.J, ∀ z : Pair, z.fst ∈ ScaledPhase.D → z.snd ∈ ScaledPhase.M →
          jet m (fun w : Pair => d.symbol s w - ‖w.snd‖) z ≤ C * ε ∧
          jet m (d.symbol s) z ≤ C := by
  obtain ⟨C,hC,h⟩ := pointwise m hΛ hl
  refine ⟨C,hC,fun d => ⟨fun _ hs Y _ hp => d.speed hs Y hp, ?_⟩⟩
  intro ε he hj s hs z hy hp
  exact h hs he ⟨hp.1.le, hp.2.le⟩ (hj s hs z.fst hy)

end Curvature.Exterior.SymbolJets
