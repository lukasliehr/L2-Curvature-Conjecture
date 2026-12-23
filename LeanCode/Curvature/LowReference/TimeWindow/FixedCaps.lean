import Curvature.LowReference.TimeWindow.Scalar

/-!
# Cap estimates on the original signed family

Lemma `st:a33-reference-window:fixed-caps`. For a smooth maximal slab with `0 < n ≤ 1`, a bounded
connection array and a finite supremum of `‖R(t)‖_{H¹(Σ_t)}`, and for a signed pair of phases whose
maps `x ↦ (u_σ,d_ωu_σ)` are charts with one comparison constant `C`, the flux quantity `Φ₂` and the
running supremum `R₈` of the scalar constants `Φ₈^ref` are finite, vanish at zero, and their squares
have increments of at most `2C^{7/2}K_R²(s-q)` and `a_∞²(s-q)`. No initial size bound, bootstrap
assumption or Coulomb condition is used. For positive end times the two quantities are the labels
(B2) and (B8') of the fixed-phase convention on the prefix.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Harmonic (X)
open Strategy (Slab Phases)

universe u

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

local notation "S₃" => 𝓘(ℝ,X)

/-- The increment of a square in extended and in real numbers. -/
theorem real_increment {a b : ℝ≥0∞} {k : ℝ} (hk : 0 ≤ k) (ha : a < ⊤) (hab : a ≤ b)
    (h : b ^ 2 ≤ a ^ 2 + ENNReal.ofReal k) : b < ⊤ ∧ 0 ≤ b.toReal ^ 2 - a.toReal ^ 2 ∧
      b.toReal ^ 2 - a.toReal ^ 2 ≤ k := by
  have hf : a ^ 2 + ENNReal.ofReal k < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top ha,ENNReal.ofReal_lt_top⟩
  have hb : b < ⊤ := by
    by_contra hn
    rw [not_lt_top_iff.mp hn] at h
    exact absurd (h.trans_lt hf) (by simp)
  refine ⟨hb,sub_nonneg.mpr (pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hb.ne hab) 2),sub_le_iff_le_add'.mpr ?_⟩
  have H := ENNReal.toReal_mono hf.ne h
  rwa [ENNReal.toReal_add (ENNReal.pow_lt_top ha).ne ENNReal.ofReal_ne_top,ENNReal.toReal_pow,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hk] at H

theorem ofReal_mul_sq {k : ℝ} (hk : 0 ≤ k) {b : ℝ≥0∞} (hb : b < ⊤) :
    ENNReal.ofReal k * b ^ 2 = ENNReal.ofReal (k * b.toReal ^ 2) := by
  rw [ENNReal.ofReal_mul hk,ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hb.ne]

variable {S : Slab.{u}} (hn : ∀ p, S.n p ≤ 1) {Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero} {P : Phases S}
    {C : ℝ}

include hn

/-- `Φ₂` is finite on `[0,S]`. -/
theorem flux_finite (hC : Terminal.ChartComparison (P.inLabels Ψ) C)
    (hR : curvatureSup S 0 S.τ < ⊤) {s : ℝ} (hs : s ≤ S.τ) : flux P s < ⊤ := by
  refine (flux_mono P (le_max_right 0 s)).trans_lt ?_
  have hm : max 0 s ≤ S.τ := max_le S.positive.le hs
  have h := flux_increment hn hC le_rfl hm
  rw [flux_zero,zero_pow two_ne_zero,zero_add] at h
  have hK : curvatureSup S 0 (max 0 s) < ⊤ :=
    (curvatureSup_mono (Icc_subset_Icc_right hm)).trans_lt hR
  have hf := h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hK))
  by_contra ht
  rw [not_lt_top_iff.mp ht] at hf
  exact absurd hf (by simp)

/-- The scalar constants and their running suprema are finite. -/
theorem scalarSup_finite (hA : S.sup (S.len S.A) < ⊤) {s : ℝ} (hs : s ≤ S.τ) :
    scalarSup P s < ⊤ := by
  have h := scalarSup_increment hn P hA le_rfl hs
  rw [scalarSup_zero,zero_pow two_ne_zero,zero_add] at h
  have hf := h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hA))
  by_contra ht
  rw [not_lt_top_iff.mp ht] at hf
  exact absurd hf (by simp)

theorem scalar_finite (hA : S.sup (S.len S.A) < ⊤) (s : ℝ) : scalar P s < ⊤ := by
  by_cases h : 0 < s ∧ s ≤ S.τ
  · exact (le_iSup₂ (f := fun r (_ : r ∈ Icc 0 s) => scalar P r) s ⟨h.1.le,le_rfl⟩).trans_lt
      (scalarSup_finite hn hA h.2)
  · rw [scalar,dif_neg h]
    exact ENNReal.zero_lt_top

/-- **Lemma** `st:a33-reference-window:fixed-caps`. Here `K_R = sup_{q≤t≤s} ‖R(t)‖_{H¹(Σ_t)}` and
`a_∞ = sup |A|`. -/
theorem fixed_caps (hC : Terminal.ChartComparison (P.inLabels Ψ) C)
    (hA : S.sup (S.len S.A) < ⊤) (hR : curvatureSup S 0 S.τ < ⊤) :
    flux P 0 = 0 ∧ (∀ s ∈ Icc 0 S.τ, flux P s < ⊤) ∧
    (∀ q s : ℝ, 0 ≤ q → q ≤ s → s ≤ S.τ → 0 ≤ (flux P s).toReal ^ 2 - (flux P q).toReal ^ 2 ∧
      (flux P s).toReal ^ 2 - (flux P q).toReal ^ 2 ≤
        2 * C ^ (7/2 : ℝ) * (curvatureSup S q s).toReal ^ 2 * (s - q)) ∧
    scalar P 0 = 0 ∧ (∀ s ∈ Icc 0 S.τ, scalar P s < ⊤) ∧ scalarSup P 0 = 0 ∧
    (∀ s ∈ Icc 0 S.τ, scalarSup P s < ⊤) ∧
    ∀ q s : ℝ, 0 ≤ q → q ≤ s → s ≤ S.τ →
      0 ≤ (scalarSup P s).toReal ^ 2 - (scalarSup P q).toReal ^ 2 ∧
      (scalarSup P s).toReal ^ 2 - (scalarSup P q).toReal ^ 2 ≤
        (S.sup (S.len S.A)).toReal ^ 2 * (s - q) := by
  refine ⟨flux_zero P,fun s hs => flux_finite hn hC hR hs.2,fun q s hq hqs hs => ?_,scalar_zero P,
    fun s _ => scalar_finite hn hA s,scalarSup_zero P,fun s hs => scalarSup_finite hn hA hs.2,
    fun q s hq hqs hs => ?_⟩
  · have hc := hC.one_le
    have hd : 0 ≤ s - q := sub_nonneg.mpr hqs
    have hk : 0 ≤ 2 * C ^ 3 * (s - q) :=
      mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (zero_le_one.trans hc) 3)) hd
    have hK : curvatureSup S q s < ⊤ :=
      (curvatureSup_mono (Icc_subset_Icc hq hs)).trans_lt hR
    have h := flux_increment hn hC hq hs
    rw [ofReal_mul_sq hk hK] at h
    have H := (real_increment (mul_nonneg hk (sq_nonneg _))
      (flux_finite hn hC hR (hqs.trans hs)) (flux_mono P hqs) h).2
    refine ⟨H.1,H.2.trans ?_⟩
    have hp : C ^ 3 ≤ C ^ (7/2 : ℝ) := by
      rw [← Real.rpow_natCast C 3]
      exact Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hp
      (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg (curvatureSup S q s).toReal)) hd)
    linear_combination hm
  · have hd : 0 ≤ s - q := sub_nonneg.mpr hqs
    have h := scalarSup_increment hn P hA hq hs
    rw [ofReal_mul_sq hd hA] at h
    have H := (real_increment (mul_nonneg hd (sq_nonneg _))
      (scalarSup_finite hn hA (hqs.trans hs)) (scalarSup_mono P hqs) h).2
    exact ⟨H.1,H.2.trans_eq (mul_comm _ _)⟩

end Curvature.LowReference.TimeWindow
