import Curvature.Sobolev.Hs
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sharp integrability threshold of the Fourier weight

For `st:fm004-1:weighted-interpolation`, it suffices to prove divergence
at the critical exponent. Monotonicity then rules out every smaller
exponent, including nonpositive ones. The critical radial tail dominates
a positive multiple of `1/r`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

namespace Curvature.Sobolev

variable {d : ℕ} {σ : ℝ}

/-- The extended constant of `sc:fourier:embedding` (a). -/
def embeddingConstant (d : ℕ) (σ : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun ξ : Domain d ↦ weight ξ ^ (-σ)) 2 volume

theorem embeddingConstant_antitone (d : ℕ) : Antitone (embeddingConstant d) := by
  intro s t hst
  refine eLpNorm_mono fun ξ ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) (-t)).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) (-s)).le]
  exact weight_pow_mono (neg_le_neg hst) ξ

theorem inverse_weight_sq (σ : ℝ) (ξ : Domain d) :
    ‖weight ξ ^ (-σ)‖ ^ 2 = (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-σ) := by
  rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) _).le,
    ← Real.rpow_mul_natCast (weight_pos ξ).le, mul_comm, Real.rpow_natCast_mul (weight_pos ξ).le,
    weight_sq]

theorem embeddingConstant_eq (d : ℕ) (σ : ℝ) :
    embeddingConstant d σ = (∫⁻ ξ : Domain d,
      ENNReal.ofReal ((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-σ))) ^ (1 / 2 : ℝ) := by
  rw [embeddingConstant, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), inverse_weight_sq]

theorem weight_memLp_iff (d : ℕ) (σ : ℝ) :
    MemLp (fun ξ : Domain d ↦ weight ξ ^ (-σ)) 2 ↔
      Integrable (fun ξ : Domain d ↦ (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-σ)) := by
  have hc := (weight_pow_growth (V := Domain d) (-σ)).1.continuous
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simp_rw [inverse_weight_sq]

theorem inverse_weight_memLp (hs : (d : ℝ) / 2 < σ) :
    MemLp (fun ξ : Domain d ↦ weight ξ ^ (-σ)) 2 := by
  apply (weight_memLp_iff d σ).mpr
  have hd : (Module.finrank ℝ (Domain d) : ℝ) < 2 * σ := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have hh := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (Domain d))) hd
  have hm : Measurable (fun ξ : Domain d ↦ (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-σ)) := by fun_prop
  refine hh.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), show -(2 * σ) / 2 = -σ by ring]
  apply Real.rpow_le_rpow_of_nonpos (by positivity)
  · have hc : 1 ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
    exact add_le_add_right (le_mul_of_one_le_left (sq_nonneg _) hc) _
  · have : 0 ≤ (d : ℝ) := by positivity
    linarith

private theorem critical_tail_bound (d : ℕ) [NeZero d] {r : ℝ} (hr : 1 < r) :
    r⁻¹ ≤ (√(1 + 4 * π ^ 2)) ^ d *
      (r ^ (d - 1) * (1 + 4 * π ^ 2 * r ^ 2) ^ (-((d : ℝ) / 2))) := by
  have hr' : 0 < r := zero_lt_one.trans hr
  let c := √(1 + 4 * π ^ 2)
  let w := √(1 + 4 * π ^ 2 * r ^ 2)
  have hc : 0 < c := by unfold c; positivity
  have hw : 0 < w := by unfold w; positivity
  have hwr : w ≤ c * r := by
    unfold w c
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have he : (1 + 4 * π ^ 2 * r ^ 2) ^ (-((d : ℝ) / 2)) = (w ^ d)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    unfold w
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    ring_nf
  rw [he, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < w ^ d),
    inv_mul_le_iff₀ hr']
  calc
    _ ≤ (c * r) ^ d := pow_le_pow_left₀ hw.le hwr _
    _ = _ := by
      have hd : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d))
      rw [mul_pow, mul_left_comm r, ← pow_succ', hd]

theorem critical_weight_not_memLp (d : ℕ) [NeZero d] :
    ¬ MemLp (fun ξ : Domain d ↦ weight ξ ^ (-((d : ℝ) / 2))) 2 := by
  intro hs
  let f := fun r : ℝ ↦ (1 + 4 * π ^ 2 * r ^ 2) ^ (-((d : ℝ) / 2))
  have hi := (integrable_fun_norm_addHaar (volume : Measure (Domain d)) (f := f)).mp
    ((weight_memLp_iff _ _).mp hs)
  rw [finrank_euclideanSpace_fin] at hi
  have ht := (hi.mono_set (Ioi_subset_Ioi zero_le_one)).integrable.const_mul
    ((√(1 + 4 * π ^ 2)) ^ d)
  have hb : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Ioi 1) := by
    refine ht.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 1 < r := hr
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (by positivity)]
    exact critical_tail_bound d hr'
  exact lt_irrefl _ ((integrableOn_Ioi_rpow_iff zero_lt_one).mp hb)

theorem embeddingConstant_lt_top_iff (d : ℕ) [NeZero d] (σ : ℝ) :
    embeddingConstant d σ < ∞ ↔ (d : ℝ) / 2 < σ := by
  constructor
  · intro h
    by_contra! hle
    exact critical_weight_not_memLp d
      ⟨(weight_pow_growth _).1.continuous.aestronglyMeasurable,
        (embeddingConstant_antitone d hle).trans_lt h⟩
  · exact fun hs ↦ (inverse_weight_memLp hs).2

/-- The factor on the right is exactly the `L²` size of the reciprocal weight. -/
theorem weighted_l1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : Domain d → E} (hs : (d : ℝ) / 2 < σ)
    (hh : MemLp (fun ξ ↦ weight ξ ^ σ • h ξ) 2) :
    Integrable h ∧ eLpNorm h 1 volume ≤ embeddingConstant d σ *
      eLpNorm (fun ξ ↦ weight ξ ^ σ • h ξ) 2 volume := by
  have hw := inverse_weight_memLp hs
  have he : (fun ξ : Domain d ↦ weight ξ ^ (-σ)) • (fun ξ ↦ weight ξ ^ σ • h ξ) = h := by
    funext ξ
    rw [Pi.smul_apply', ← mul_smul, mul_comm, weight_cancel, one_smul]
  have hi : MemLp ((fun ξ : Domain d ↦ weight ξ ^ (-σ)) • (fun ξ ↦ weight ξ ^ σ • h ξ)) 1 :=
    hh.smul hw
  have hb := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hh.1 hw.1
  rw [he] at hi hb
  exact ⟨memLp_one_iff_integrable.mp hi, hb⟩

end Curvature.Sobolev
