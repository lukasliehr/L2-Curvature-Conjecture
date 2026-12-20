import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Extended sequence and restricted function norms

Definition 8.1, `st:sequence:conventions` (part02.tex, lines 4337–4380).
We use mathlib's extended nonnegative reals, sums and essential suprema.
The identities hold for arbitrary index types, including countable and
empty types. No bound depends on the size of the finite subsums.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Sequence

theorem extended_arithmetic (t : ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    t + ∞ = ∞ ∧ (0 < t → t * ∞ = ∞) ∧ (0 : ℝ≥0∞) * ∞ = 0 ∧
    t ^ (0 : ℝ) = 1 ∧ (0 : ℝ≥0∞) ^ s = 0 ∧ ∞ ^ s = ∞ ∧ (1 : ℝ≥0∞) / ∞ = 0 := by
  simp [ENNReal.zero_rpow_of_pos hs, ENNReal.top_rpow_of_pos hs]
  exact fun h => ENNReal.mul_top h.ne'

variable {ι : Type*}

theorem sum_eq_sup (a : ι → ℝ≥0∞) : ∑' i, a i = ⨆ J : Finset ι, ∑ i ∈ J, a i :=
  ENNReal.tsum_eq_iSup_sum

theorem sup_empty [IsEmpty ι] (a : ι → ℝ≥0∞) : (⨆ i, a i) = 0 := by simp

/-- Extended square-sum norm for nonnegative entries. -/
def ellTwo (a : ι → ℝ≥0∞) : ℝ≥0∞ :=
  (∑' i, a i ^ 2) ^ (1 / 2 : ℝ)

theorem ellTwo_empty [IsEmpty ι] (a : ι → ℝ≥0∞) : ellTwo a = 0 := by
  simp [ellTwo, ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 2⁻¹ by positivity)]

variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- The family may take values in different normed spaces. -/
def familyNorm (a : ∀ i, E i) : ℝ≥0∞ := ellTwo fun i => ‖a i‖ₑ

theorem familyNorm_lt_top_iff (a : ∀ i, E i) :
    familyNorm a < ∞ ↔ Summable (fun i => ‖a i‖ ^ 2) := by
  rw [familyNorm, ellTwo, ENNReal.rpow_lt_top_iff_of_pos (by positivity)]
  constructor
  · intro h
    simpa using ENNReal.summable_toReal h.ne
  · intro h
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
      lt_top_iff_ne_top.mpr h.tsum_ofReal_ne_top

theorem memℓp_two_iff (a : ∀ i, E i) : Memℓp a 2 ↔ familyNorm a < ∞ := by
  rw [memℓp_gen_iff (by norm_num), familyNorm_lt_top_iff]
  simp

theorem sum_sq_toReal (a : ∀ i, E i) :
    (∑' i, ‖a i‖ₑ ^ 2).toReal = ∑' i, ‖a i‖ ^ 2 := by
  rw [ENNReal.tsum_toReal_eq (by intro i; simp)]
  simp

/-- Convergence along inclusion of finite subsets, with the value given
by the extended sum. -/
theorem tendsto_sum_sq {a : ∀ i, E i} (ha : familyNorm a < ∞) :
    Tendsto (fun J : Finset ι => ∑ i ∈ J, ‖a i‖ ^ 2) atTop (𝓝 (∑' i, ‖a i‖ₑ ^ 2).toReal) := by
  rw [sum_sq_toReal]
  exact ((familyNorm_lt_top_iff a).mp ha).hasSum

theorem norm_lp_two (a : lp E 2) : ‖a‖ = (familyNorm a).toReal := by
  rw [familyNorm, ellTwo, ← ENNReal.toReal_rpow, sum_sq_toReal,
    lp.norm_eq_tsum_rpow (by norm_num)]
  simp

section Restricted

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  {μ : Measure X} {U : Set X} {p : ℝ≥0∞} {f : X → V}

theorem restricted_finite (hp : 1 ≤ p) (hfin : p < ∞) :
    eLpNorm f p (μ.restrict U) =
      (∫⁻ x in U, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
  eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' hfin.ne

theorem restricted_infty :
    eLpNorm f ∞ (μ.restrict U) = essSup (fun x => ‖f x‖ₑ) (μ.restrict U) :=
  eLpNorm_exponent_top

/-- Only the length must be measurable. No strong measurability of the
vector-valued function is required. -/
theorem integrable_indicator_norm_rpow (hf : Measurable (fun x => ‖f x‖))
    (hU : MeasurableSet U) (hp : 1 ≤ p) (hfin : p < ∞)
    (h : eLpNorm f p (μ.restrict U) < ∞) :
    Integrable (U.indicator (fun x => ‖f x‖ ^ p.toReal)) μ := by
  have hn : MemLp (fun x => ‖f x‖) p (μ.restrict U) :=
    ⟨hf.aestronglyMeasurable, by rwa [eLpNorm_norm]⟩
  apply (integrable_indicator_iff hU).mpr
  simpa only [norm_norm, IntegrableOn] using hn.integrable_norm_rpow (zero_lt_one.trans_le hp).ne' hfin.ne

end Restricted
end Curvature.Sequence
