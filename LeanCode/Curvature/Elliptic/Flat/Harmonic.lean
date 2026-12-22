import Curvature.Elliptic.Flat.Cutoff

/-!
# Harmonic uniqueness in a sum of two spaces

Lemma `st:fd154-1:harmonic`. The cut Newton potential of a test is inserted in the
hypothesis. Its error is an average over a ball of radius `2R`, which tends to zero for
each summand separately.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real Distributions
noncomputable section

namespace Curvature.Elliptic.Flat
open CZ
open Sobolev (axis)
open RadialCutoff (c₀ c₀_ge)

variable {E : Type*} [NormedAddCommGroup E] {F : X → E} {p r : ℝ}

theorem ball_integral (hp : 1 ≤ p) (hF : MemLp F (ENNReal.ofReal p) volume) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in closedBall (0:X) (2*R), ‖F x‖ ≤ (eLpNorm F (ENNReal.ofReal p) volume).toReal *
      (R ^ 3 * (8 * (volume (ball (0:X) 1)).toReal)) ^ (1 - 1/p) := by
  have h0 := zero_lt_one.trans_le hp
  have he : 0 ≤ 1 - 1/p := sub_nonneg.mpr ((div_le_one h0).mpr hp)
  have hv : volume (closedBall (0:X) (2*R)) =
      ENNReal.ofReal ((2*R) ^ 3) * volume (ball (0:X) 1) := by
    rw [Measure.addHaar_closedBall _ _ (by positivity),dim]
  have hb : volume (ball (0:X) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal p)
    (ENNReal.one_le_ofReal.mpr hp) (hF.1.restrict (s := closedBall (0:X) (2*R)))
  rw [Measure.restrict_apply_univ,hv,ENNReal.toReal_one,ENNReal.toReal_ofReal h0.le,div_one] at h
  have h' := h.trans (mul_le_mul_left (eLpNorm_mono_measure F Measure.restrict_le_self) _)
  have ht : eLpNorm F (ENNReal.ofReal p) volume *
      (ENNReal.ofReal ((2*R) ^ 3) * volume (ball (0:X) 1)) ^ (1 - 1/p) ≠ ⊤ :=
    ENNReal.mul_ne_top hF.2.ne (ENNReal.rpow_ne_top_of_nonneg he
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb))
  have hn := ENNReal.toReal_mono ht h'
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hn
  rw [integral_norm_eq_lintegral_enorm hF.1.restrict,← eLpNorm_one_eq_lintegral_enorm]
  refine hn.trans (le_of_eq ?_)
  congr 2
  ring

/-- Averages over balls of radius `2R` tend to zero. -/
theorem average_tendsto (hp : 1 ≤ p) (hF : MemLp F (ENNReal.ofReal p) volume) :
    Tendsto (fun R : ℝ => (R⁻¹) ^ 3 * ∫ x in closedBall (0:X) (2*R), ‖F x‖) atTop (𝓝 0) := by
  have h0 := zero_lt_one.trans_le hp
  set A := (eLpNorm F (ENNReal.ofReal p) volume).toReal
  set κ := 8 * (volume (ball (0:X) 1)).toReal
  have hκ : 0 ≤ κ := by positivity
  have ht : Tendsto (fun R : ℝ => A * κ ^ (1 - 1/p) * (R ^ 3) ^ (-(1/p))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (one_div_pos.mpr h0)).comp
      (tendsto_pow_atTop (α := ℝ) three_ne_zero)).const_mul (A * κ ^ (1 - 1/p))
    rwa [mul_zero] at h
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with R hR
    refine (mul_le_mul_of_nonneg_left (ball_integral hp hF hR.le) (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) hκ,show (1:ℝ) - 1/p = 1 + -(1/p) by ring,
      Real.rpow_add (pow_pos hR 3),Real.rpow_one]
    change (R⁻¹) ^ 3 * (A * (R ^ 3 * (R ^ 3) ^ (-(1/p)) * κ ^ (1 + -(1/p)))) =
      A * κ ^ (1 + -(1/p)) * (R ^ 3) ^ (-(1/p))
    have h : (R⁻¹) ^ 3 * R ^ 3 = 1 := by rw [← mul_pow,inv_mul_cancel₀ hR.ne',one_pow]
    linear_combination (A * κ ^ (1 + -(1/p)) * (R ^ 3) ^ (-(1/p))) * h

/-- A function of `L^p + L^r` which annihilates all Laplacians of tests vanishes. -/
theorem harmonic (hp : 1 < p) (hr : 1 < r) {F₁ F₂ : X → ℝ}
    (h₁ : MemLp F₁ (ENNReal.ofReal p) volume) (h₂ : MemLp F₂ (ENNReal.ofReal r) volume)
    (h : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (F₁ x + F₂ x) * laplacian φ x = 0) :
    (fun x => F₁ x + F₂ x) =ᵐ[volume] 0 := by
  have hl : LocallyIntegrable (fun x => F₁ x + F₂ x) volume :=
    (h₁.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp.le)).add
      (h₂.locallyIntegrable (ENNReal.one_le_ofReal.mpr hr.le))
  have key (ψ : X → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
      ∫ x, (F₁ x + F₂ x) * ψ x = 0 := by
    obtain ⟨R₀,hR₀,hs⟩ := hk.isCompact.isBounded.exists_pos_norm_le
    set I := ∫ y, ‖ψ y‖
    have hc : (0:ℝ) < c₀ := zero_lt_one.trans_le c₀_ge
    have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
    have ht := ((average_tendsto hp.le h₁).add (average_tendsto hr.le h₂)).const_mul (9 * c₀ * I)
    rw [add_zero,mul_zero] at ht
    refine norm_le_zero_iff.mp (ge_of_tendsto ht ?_)
    filter_upwards [eventually_ge_atTop (2*R₀)] with R hR
    have hR' : 0 < R := (by positivity : 0 < 2*R₀).trans_le hR
    let φ := fun x => Cut.χ R x • potential ψ x
    have hφ : ContDiff ℝ ∞ φ := (Cut.smooth hR').smul (potential_smooth hψ hk)
    have hφ' : HasCompactSupport φ := (Cut.compact hR').smul_right
    have he := h φ hφ hφ'
    have hi (g : X → ℝ) (hg : Continuous g) (hg' : HasCompactSupport g) :
        Integrable (fun x => (F₁ x + F₂ x) * g x) volume := by
      simpa only [smul_eq_mul,mul_comm] using hl.integrable_smul_left_of_hasCompactSupport hg hg'
    have hψ' := hi ψ hψ.continuous hk
    have hL := hi _ (laplacian_smooth hφ).continuous (laplacian_support hφ')
    have hd : ∫ x, (F₁ x + F₂ x) * ψ x = -∫ x, (F₁ x + F₂ x) * (laplacian φ x - ψ x) := by
      simp only [mul_sub]
      rw [integral_sub hL hψ',he,zero_sub,neg_neg]
    rw [hd,norm_neg]
    let B := closedBall (0:X) (2*R)
    have hB : MeasurableSet B := isClosed_closedBall.measurableSet
    have h₁' : IntegrableOn (fun x => ‖F₁ x‖) B volume :=
      ((h₁.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp.le)).integrableOn_isCompact
        (isCompact_closedBall _ _)).norm
    have h₂' : IntegrableOn (fun x => ‖F₂ x‖) B volume :=
      ((h₂.locallyIntegrable (ENNReal.one_le_ofReal.mpr hr.le)).integrableOn_isCompact
        (isCompact_closedBall _ _)).norm
    calc ‖∫ x, (F₁ x + F₂ x) * (laplacian φ x - ψ x)‖
        ≤ ∫ x, B.indicator (fun x => 9 * c₀ * I * (R⁻¹) ^ 3 * (‖F₁ x‖ + ‖F₂ x‖)) x := by
          refine norm_integral_le_of_norm_le ((integrable_indicator_iff hB).mpr
            ((h₁'.add h₂').const_mul _)) (.of_forall fun x => ?_)
          have hx := cut_error hψ hk hR' (fun y hy => by linarith [hs y hy]) x
          rw [norm_mul]
          by_cases hm : x ∈ B
          · rw [indicator_of_mem hm] at hx ⊢
            rw [mul_comm]
            exact mul_le_mul hx (norm_add_le _ _) (norm_nonneg _) (by positivity)
          · rw [indicator_of_notMem hm] at hx ⊢
            rw [le_antisymm hx (norm_nonneg _),mul_zero]
      _ = _ := by
          rw [integral_indicator hB,integral_const_mul,integral_add h₁' h₂']
          ring
  have ha := Sobolev.test_separation (μ := volume) (Ω := ⊤) (f := fun x => F₁ x + F₂ x)
    (hl.locallyIntegrableOn _) fun φ => by
      simpa [mul_comm] using key φ φ.contDiff φ.hasCompactSupport
  simpa using ha

/-- The case of one square integrable function. -/
theorem harmonic_two {F : X → ℝ} (hF : MemLp F 2 volume)
    (h : ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, F x * laplacian φ x = 0) :
    F =ᵐ[volume] 0 := by
  have h₂ : MemLp F (ENNReal.ofReal 2) volume := by rwa [ENNReal.ofReal_ofNat]
  have h₀ : MemLp (fun _ : X => (0:ℝ)) (ENNReal.ofReal 2) volume := MemLp.zero'
  simpa only [add_zero] using harmonic one_lt_two one_lt_two h₂ h₀ (by simpa only [add_zero] using h)

end Curvature.Elliptic.Flat
