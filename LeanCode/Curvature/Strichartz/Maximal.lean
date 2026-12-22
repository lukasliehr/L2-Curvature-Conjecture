import Curvature.Strichartz.Maximal.Weak
import Curvature.Strichartz.Maximal.Layers

/-!
# The sharp constants of the centred maximal estimate

For `sc:strichartz:maximal` integrate the weak estimate at half-height.
The weighted layer formula handles infinite values before any
replacement is made. The final representative uses zero on precisely
the divergence set.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strichartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℂ} {p t : ℝ}

def maximalCost (d : ℕ) (p : ℝ) := 2 * (3 ^ d * p / (p-1)) ^ (1 / p)

theorem maximalCost_pos (d : ℕ) (hp : 1 < p) : 0 < maximalCost d p := by
  have hp₀ := zero_lt_one.trans hp
  have hh := sub_pos.mpr hp
  unfold maximalCost
  positivity

theorem maximalCost_pow (d : ℕ) (hp : 1 < p) (a : ℝ≥0∞) :
    (ENNReal.ofReal (maximalCost d p) * a) ^ p =
      (2:ℝ≥0∞) ^ p * (ENNReal.ofReal p * (3 ^ d * (a ^ p / ENNReal.ofReal (p-1)))) := by
  have hp₀ := zero_lt_one.trans hp
  have hh := sub_pos.mpr hp
  rw [maximalCost,ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),one_div,
    ENNReal.rpow_inv_rpow hp₀.ne',ENNReal.ofReal_div_of_pos hh,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (3:ℝ)^d),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3),ENNReal.ofReal_ofNat]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem weighted_split (hf : LocallyIntegrable f volume) (hb : Measurable f)
    (ht : 0 < t) (p : ℝ) :
    ENNReal.ofReal (t ^ (p-1)) * volume {x | ENNReal.ofReal t < maximal f x / 2} ≤
      3 ^ finrank ℝ E * (ENNReal.ofReal (t ^ (p-1-1)) *
        ∫⁻ y in {y | ENNReal.ofReal t < ‖f y‖ₑ}, ‖f y‖ₑ) := by
  refine (mul_le_mul_right (split_level hf hb ht) _).trans_eq ?_
  rw [Real.rpow_sub_one ht.ne' (p-1),ENNReal.ofReal_div_of_pos ht]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem maximal_integral (hf : LocallyIntegrable f volume) (hb : Measurable f) (hp : 1 < p) :
    (∫⁻ x, (maximal f x / 2) ^ p) ≤ ENNReal.ofReal p *
      (3 ^ finrank ℝ E * (eLpNorm f (ENNReal.ofReal p) volume ^ p / ENNReal.ofReal (p-1))) := by
  rw [half_layers (maximal_measurable hf) (zero_lt_one.trans hp),
    ← input_layers hb hp,← lintegral_const_mul' (3 ^ finrank ℝ E) _ (by finiteness)]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi ?_) _
  exact fun _ ht => weighted_split hf hb ht p

theorem maximal_bound_borel (hf : LocallyIntegrable f volume) (hb : Measurable f) (hp : 1 < p) :
    eLpNorm (maximal f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (maximalCost (finrank ℝ E) p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp₀ := zero_lt_one.trans hp
  rw [← ENNReal.rpow_le_rpow_iff hp₀,power_norm _ hp₀,maximalCost_pow _ hp]
  refine le_trans (b := (2:ℝ≥0∞) ^ p * ∫⁻ x, (maximal f x / 2) ^ p) ?_
    (mul_le_mul_right (maximal_integral hf hb hp) _)
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine le_of_eq (lintegral_congr fun x => ?_)
  rw [enorm_eq_self,← ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
    ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

theorem extended_version {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ≥0∞} (hu : Measurable u) (hp : 0 < p) (h : eLpNorm u (ENNReal.ofReal p) μ < ⊤) :
    (∀ᵐ x ∂μ, u x < ⊤) ∧ MemLp (fun x => (u x).toReal) (ENNReal.ofReal p) μ ∧
    eLpNorm (fun x => (u x).toReal) (ENNReal.ofReal p) μ = eLpNorm u (ENNReal.ofReal p) μ := by
  have hi := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top h
  simp only [enorm_eq_self,ENNReal.toReal_ofReal hp.le] at hi
  have hf : ∀ᵐ x ∂μ, u x < ⊤ := by
    filter_upwards [ae_lt_top (hu.pow_const p) hi.ne] with x hx
    exact lt_top_iff_ne_top.mpr (mt (ENNReal.rpow_eq_top_iff_of_pos hp).mpr hx.ne)
  have he : eLpNorm (fun x => (u x).toReal) (ENNReal.ofReal p) μ = eLpNorm u (ENNReal.ofReal p) μ := by
    refine eLpNorm_congr_enorm_ae (hf.mono fun x hx => ?_)
    rw [enorm_eq_self,Real.enorm_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx.ne]
  exact ⟨hf,⟨hu.ennreal_toReal.aestronglyMeasurable,he.trans_lt h⟩,he⟩

theorem maximal_Lp (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) volume) :
    (∀ᵐ x ∂volume, maximal f x < ⊤) ∧
    MemLp (fun x => (maximal f x).toReal) (ENNReal.ofReal p) volume ∧
    eLpNorm (fun x => (maximal f x).toReal) (ENNReal.ofReal p) volume =
      eLpNorm (maximal f) (ENNReal.ofReal p) volume ∧
    eLpNorm (maximal f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (maximalCost (finrank ℝ E) p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hm := hf.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp.le)
  have he := hf.1.ae_eq_mk
  have hb := maximal_bound_borel (hm.congr he) hf.1.stronglyMeasurable_mk.measurable hp
  rw [← maximal_congr he,← eLpNorm_congr_ae he] at hb
  obtain ⟨h₁,h₂,h₃⟩ := extended_version (maximal_measurable hm) (zero_lt_one.trans hp)
    (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2))
  exact ⟨h₁,h₂,h₃,hb⟩

end Curvature.Strichartz

