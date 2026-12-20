import Curvature.Extension.Ball.Energy
import Curvature.Measure.LengthTriangle

/-!
# Summing the exterior derivatives

Local finiteness identifies the differentiated reflection pointwise.
The countable L² triangle inequality then sums the polar estimates
against the absolute moments, with no truncation near the sphere.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} {δ B L : ℝ} {x : X}

theorem exterior_deriv_series (hd : 0 < δ) (hg : ContDiff ℝ ∞ g) (i : ℕ)
    (hx : 1 < ‖x‖) :
    HasSum (fun k => a k • iteratedFDeriv ℝ i (collarTerm δ (2 ^ k) g) x)
      (iteratedFDeriv ℝ i (extend δ g) x) := by
  let t := (‖x‖ - 1) / 2
  have ht : 0 < t := by unfold t; linarith
  have ht' : t < ‖x‖ - 1 := by unfold t; linarith
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (δ / t)))
  let V (k : ℕ) := a k • collarTerm δ (2 ^ k) g
  have he : extend δ g =ᶠ[𝓝 x] ∑ k ∈ Finset.range n, V k := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (show 1 + t < ‖x‖ by linarith))] with y hy
    have hy' : 1 + t < ‖y‖ := hy
    rw [extend_outside δ g (by linarith : 1 < ‖y‖), reflected, Finset.sum_apply]
    rw [tsum_eq_sum (s := Finset.range n)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [term, b_eq]
      exact congrArg (a k • ·) (collarTerm_eq δ (2 ^ k) g y).symm
    · exact fun k hk => term_zero hd g _ k (show t ≤ ‖y‖ - 1 by linarith)
        ((div_le_iff₀ ht).mp (hn k (not_lt.mp (mt Finset.mem_range.mpr hk))))
  have hV (k : ℕ) : ContDiffAt ℝ i (collarTerm δ (2 ^ k) g) x :=
    (smooth_collarTerm δ _ hg (norm_pos_iff.mp (zero_lt_one.trans hx))).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_sum_apply (f := V)
    (fun k _ => (hV k).const_smul _)]
  have he' (k : ℕ) : iteratedFDeriv ℝ i (V k) x =
      a k • iteratedFDeriv ℝ i (collarTerm δ (2 ^ k) g) x := iteratedFDeriv_const_smul_apply (hV k)
  simp only [he']
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have h := (div_le_iff₀ ht).mp (hn k (not_lt.mp (mt Finset.mem_range.mpr hk)))
  have ht'' : δ / 2 ^ k ≤ t := (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  rw [collarTerm_deriv_zero hd (one_le_pow₀ (by norm_num)) g i (by linarith), smul_zero]

theorem collarTerm_L2 [CompleteSpace E] (hd : 0 < δ) (hd' : δ < 1 / 4) (hB : 1 ≤ B)
    (hL : 0 ≤ L) (hg : ContDiff ℝ ∞ g) (m i : ℕ)
    (hb : ∀ x ∈ annulus, ‖iteratedFDeriv ℝ i (collarTerm δ B g) x‖ ≤ L * B ^ m *
      jetLength m g ((1 - B * (‖x‖ - 1)) • direction x)) :
    eLpNorm (iteratedFDeriv ℝ i (collarTerm δ B g)) 2 (Weighted.vol (Weighted.exterior 1)) ≤
      ENNReal.ofReal (B ^ m) * (ENNReal.ofReal (2 * L) * HmNorm (Weighted.ball 1) m g) := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  apply en_le_of_sq_le
  apply (collarTerm_energy hd hd' hB hL hg m i hb).trans
  calc
    _ ≤ ENNReal.ofReal (L * B ^ m) ^ 2 *
        (ENNReal.ofReal 4 * HmNorm (Weighted.ball 1) m g ^ 2) := by
      exact mul_le_mul_right (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (div_le_self (by norm_num) hB)) _) _
    _ = _ := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_mul hL, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      ring

def absoluteMoment (m : ℕ) : ℝ := ∑' k, |a k| * ((2 : ℝ)^k)^m

theorem absoluteMoment_nonneg (m : ℕ) : 0 ≤ absoluteMoment m :=
  tsum_nonneg fun _ => by positivity

theorem exterior_L2 (hd : 0 < δ) (hd' : δ < 1 / 4) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (g : X → V), ContDiff ℝ ∞ g → ∀ i ≤ m,
      eLpNorm (iteratedFDeriv ℝ i (extend δ g)) 2 (Weighted.vol (Weighted.exterior 1)) ≤
        ENNReal.ofReal C * HmNorm (Weighted.ball 1) m g := by
  obtain ⟨L, hL, hL'⟩ := collarTerm_bound.{u} hd m
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hM := absoluteMoment_nonneg m
  refine ⟨absoluteMoment m * (2 * L), by positivity, fun {V} _ _ _ g hg i hi => ?_⟩
  let μ := Weighted.vol (Weighted.exterior 1)
  let W (k : ℕ) := a k • iteratedFDeriv ℝ i (collarTerm δ (2 ^ k) g)
  have he : ∀ᵐ x ∂μ, HasSum (fun k => W k x) (iteratedFDeriv ℝ i (extend δ g) x) := by
    filter_upwards [ae_restrict_mem (Weighted.exterior 1).isOpen.measurableSet] with x hx
    exact exterior_deriv_series hd hg i hx
  have hm (k : ℕ) : AEStronglyMeasurable (W k) μ := by
    apply ContinuousOn.aestronglyMeasurable _ (Weighted.exterior 1).isOpen.measurableSet
    intro x hx
    have h₀ : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx)
    exact (((smooth_collarTerm δ _ hg h₀).continuousAt_iteratedFDeriv
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)).const_smul (a k)).continuousWithinAt
  have he' : (fun x => ∑' k, W k x) =ᵐ[μ] iteratedFDeriv ℝ i (extend δ g) :=
    he.mono fun _ h => h.tsum_eq
  rw [← eLpNorm_congr_ae he']
  apply (eLpNorm_tsum_le_tsum (by norm_num) hm (he.mono fun _ h => h.summable)).trans
  rw [ENNReal.ofReal_mul hM, mul_assoc, absoluteMoment,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_abs m), ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have hB : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  unfold W
  rw [eLpNorm_const_smul, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc,
    ← Real.norm_eq_abs, ofReal_norm]
  exact mul_le_mul_right (collarTerm_L2 hd hd' hB hL₀ hg m i (hL' g hg _ hB i hi)) _

end Curvature.Extension.Ball
