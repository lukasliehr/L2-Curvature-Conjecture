import Curvature.Einstein.EndWaves.Transfer.Source
import Curvature.Einstein.State.Normalized
import Curvature.Calculus.ForcedGronwall

/-!
# Weighted energy of the first spatial derivative

Part 5, Lemma 27.40 (`st:fm029-4:multiplier-energy`). The time
direction may be reversed and the constants are independent of
the cutoff and all higher norms of the solution.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer

open Iteration (Domain initialFactor one_le_initialFactor)
open Iteration.Energy (maps cost cost_nonneg)

private theorem integrated {T a c d b : ℝ} {Y F e : ℝ → ℝ} (hd : 1 ≤ d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) (ht : T ≤ 1)
    (hy : ContinuousOn Y (Icc 0 T)) (hf : ContinuousOn F (Icc 0 T))
    (he : ContinuousOn e (Icc 0 T)) (he' : ∀ s ∈ Icc 0 T, 0 ≤ e s)
    (h₀ : 0 ≤ Y 0) (hF : ∀ s ∈ Icc 0 T, F s ≤ c * (Y s + e s))
    (hY : ∀ s ∈ Icc 0 T, Y s ≤ d * Y 0 +
      b * ∫ r in (0:ℝ)..s, a * Y r + F r) :
    let k := b * (a+c)
    ∀ t ∈ Icc 0 T, Y t ≤ Real.exp k * max d k * (Y 0 + ∫ r in (0:ℝ)..t, e r) := by
  intro k t h
  have hk : 0 ≤ k := by unfold k; positivity
  have h₁ : ContinuousOn (fun s => k * e s) (Icc 0 T) := continuousOn_const.mul he
  have h₂ : ContinuousOn (fun s => k * e s + k * Y s) (Icc 0 T) :=
    h₁.add (continuousOn_const.mul hy)
  have he'' : 0 ≤ᵐ[volume.restrict (Icc 0 T)] (fun s => k * e s) :=
    (ae_restrict_mem measurableSet_Icc).mono fun s hs => mul_nonneg hk (he' s hs)
  have hle (s) (hs : s ∈ Icc 0 T) :
      Y s ≤ d * Y 0 + ∫ r in (0:ℝ)..s, k * e r + k * Y r := by
    refine (hY s hs).trans (add_le_add_right ?_ _)
    rw [← intervalIntegral.integral_const_mul]
    have hi : Icc (0:ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have H : ContinuousOn (fun r => b * (a * Y r + F r)) (Icc 0 T) :=
      continuousOn_const.mul ((continuousOn_const.mul hy).add hf)
    refine intervalIntegral.integral_mono_on hs.1
      ((H.mono hi).intervalIntegrable_of_Icc hs.1)
      ((h₂.mono hi).intervalIntegrable_of_Icc hs.1) ?_
    intro r hr
    apply (mul_le_mul_of_nonneg_left (add_le_add_right (hF r (hi hr)) _) hb).trans
    unfold k
    linarith only [mul_nonneg (mul_nonneg hb ha) (he' r (hi hr))]
  have hh := Calculus.forced_gronwall hk hy h₁.integrableOn_Icc he'' hle t h
  rw [intervalIntegral.integral_const_mul] at hh
  have hi : 0 ≤ ∫ r in (0:ℝ)..t, e r :=
    intervalIntegral.integral_nonneg h.1 (fun s hs => he' s (Icc_subset_Icc_right h.2 hs))
  rw [mul_assoc,mul_add]
  exact hh.trans (mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right hk (h.2.trans ht)))
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) h₀)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hi))
    (add_nonneg (mul_nonneg (zero_le_one.trans hd) h₀) (mul_nonneg hk hi)) (Real.exp_pos _).le)

theorem multiplier_energy {Λ L : ℝ} (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {T : ℝ} {g : X → Sym 4}, Window Λ L T g →
      ∀ p : Domain → ℝ, Cutoff p →
      ∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ t ∈ Icc 0 T,
        Z p g (σ*t) ≤ B * (Z p g 0 + ∫ s in (0:ℝ)..t, error p g (σ*s)) := by
  obtain ⟨C,hC⟩ := cost_exists hΛ
  let R := Filled.region hΛ
  let c := 3 * coefficient C L
  let k := R.timeLower⁻¹ * (cost R L + c)
  have hc : 0 ≤ c :=
    mul_nonneg (by norm_num) (coefficient_nonneg hC.nonneg (zero_le_one.trans hL))
  have hb := inv_nonneg.mpr R.timeLower_pos.le
  have hk : 0 ≤ k := mul_nonneg hb (add_nonneg (cost_nonneg _ _) hc)
  refine ⟨Real.exp k * max (initialFactor R) k,one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp_iff.mpr hk) ((one_le_initialFactor R).trans (le_max_left _ _)),?_⟩
  intro T g h p hp σ hσ
  obtain ⟨hf,hy⟩ := h.signed_energy hp hσ
  have hs : ContinuousOn (fun s => σ*s) (Icc 0 T) :=
    (continuous_const.mul continuous_id).continuousOn
  have hv : ContinuousOn (fun s => Z p g (σ*s)) (Icc 0 T) :=
    (h.Z_cont hp).comp hs (maps hσ)
  have he : ContinuousOn (fun s => error p g (σ*s)) (Icc 0 T) :=
    (h.error_cont hp).comp hs (maps hσ)
  have h' := integrated (one_le_initialFactor R) (cost_nonneg R L) hc hb h.short hv hf he
    (fun _ _ => ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    (fun _ ht => h.force_bound hp hC (maps hσ ht)) (by simpa only [mul_zero,initialFactor] using! hy)
  simpa only [mul_zero] using h'

end Curvature.Einstein.EndWaves.Transfer
