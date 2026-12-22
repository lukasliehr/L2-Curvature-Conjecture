import Curvature.Exterior.Momentum.Induction
import Curvature.Exterior.PhysicalRays

/-!
# Momentum derivatives at fixed terminal position

Lemma 70.30 (`st:fd094-2:higher-momentum`). The constants are chosen
before the scaled data, the interval, the chart and its parameters.
The two endpoint identities refer to the very same ray. Consequently
the increment at the terminal time is the momentum defect at the
prescribed position, even for zero time.
-/

open Filter Set
open scoped ContDiff Real Topology
noncomputable section

namespace Curvature.Exterior.Momentum

open RoundJets (W Index omega)
open ScaledPhase (Pair B D M)
open Optical.JetProducts (jet jet_le value)

variable {Λ R R₀ S s L H ε : ℝ} {d : ScaledPhase Λ R R₀ S} {m : ℕ}

theorem pointwise (hs : s ∈ d.J) (hR : R₀ < R/2) (hΛ : √Λ/R < 1/16)
    (hL : 1 ≤ L) (hH : 1 ≤ H) (hε : 0 ≤ ε) (hsmall : L*(1+4*L)*ε ≤ 1/8)
    (h₁ : Symbols d 1 L ε) (h₂ : Symbols d m H ε)
    (c : Index) {w : W} (hw : w ∈ domain) :
    ‖defect d c s w‖ ≤ L*ε*s ∧ jet m (defect d c s) w ≤ C L H m*ε*s := by
  obtain ⟨X,P,h⟩ := PhysicalRays.physical_rays d hs hR hΛ hL hε
    ((small_force hL hε hsmall).trans (by norm_num)) fun t ht Y hY Q hQ =>
      (value (u := d.force t) (x := WithLp.toLp 2 (Y,Q))).trans
        (h₁ t ht (WithLp.toLp 2 (Y,Q)) hY hQ).2
  have h₀ : ‖defect d c s w‖ ≤ L*ε*s := by
    change ‖d.q s w.fst (omega c w.snd)‖ ≤ _
    rw [h.terminal_q hs hw.1,h.initial _ hw.1]
    exact h.increment s (right_mem_Icc.mpr hs.1) _ hw.1 _
  refine ⟨h₀,jet_le fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl|hj'
  · rw [norm_iteratedFDeriv_zero]
    exact h₀.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (low_le L H m) hε) hs.1)
  exact (positive_orders h hs hw hL hH hε hsmall h₁ h₂ c (le_refl m) j hj' hj).2

/-- Uniform exterior momentum estimate, with the low jet hypotheses
kept separate from the constants controlling higher derivatives. -/
theorem estimate (m : ℕ) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Λ R R₀ S ε : ℝ} (d : ScaledPhase Λ R R₀ S),
      R₀ < R/2 → √Λ/R < 1/16 → 0 ≤ ε → L*(1+4*L)*ε ≤ 1/8 →
      (∀ v ∈ d.J, ∀ z : Pair, z.fst ∈ D → z.snd ∈ M →
        jet 1 (d.velocity v) z ≤ L ∧ jet 1 (d.force v) z ≤ L*ε ∧
        jet m (d.velocity v) z ≤ H ∧ jet m (d.force v) z ≤ H*ε) →
      ∀ c : Index, ∀ s ∈ d.J, ∀ w : W, w.fst ∈ B → w.snd ∈ RoundJets.U →
        ‖d.q s w.fst (omega c w.snd)‖ ≤ L*ε*s ∧
          jet m (fun u : W => d.q s u.fst (omega c u.snd)) w ≤ K*ε*s := by
  refine ⟨C L H m,zero_lt_one.trans_le (hL.trans (low_le L H m)),?_⟩
  intro Λ R R₀ S ε d hR hΛ hε hsmall h c s hs w hy hz
  exact pointwise hs hR hΛ hL hH hε hsmall
    (fun t ht z hx hp => ⟨(h t ht z hx hp).1,(h t ht z hx hp).2.1⟩)
    (fun t ht z hx hp => (h t ht z hx hp).2.2) c (show w ∈ domain from ⟨hy,hz⟩)

end Curvature.Exterior.Momentum
