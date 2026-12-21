import Curvature.Sharp.Lists.Slots
import Curvature.Measure.ExtendedHolder

/-!
# Triangle inequalities for extended output sizes

The comparisons can be used without proving finiteness of
individual coordinate bounds first. The sequence and time
exponents may both be infinity.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

namespace Lists

variable {V : Type*} [NormedAddCommGroup V] {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {p q a : ℝ≥0∞} {r s T : ℝ} (C : Cutoff)

theorem class_triangle [Fact (1 ≤ p)] (hq : 1 ≤ q) (u v : Lp V p μ) :
    eLpNorm (u+v : Lp V p μ) q μ ≤ eLpNorm u q μ + eLpNorm v q μ := by
  rw [eLpNorm_congr_ae (Lp.coeFn_add u v)]
  exact eLpNorm_add_le (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hq

theorem class_scale [Fact (1 ≤ p)] [NormedSpace ℂ V] (z : ℂ) (u : Lp V p μ) :
    eLpNorm (z • u : Lp V p μ) q μ = ‖z‖ₑ * eLpNorm u q μ := by
  rw [eLpNorm_congr_ae (Lp.coeFn_smul z u),eLpNorm_const_smul]

variable [InnerProductSpace ℂ V]

theorem h_triangle (s : ℝ) (u v : H r V) :
    hSize s (u+v).frequency ≤ hSize s u.frequency + hSize s v.frequency := by
  rw [hSize_congr s (Hs.frequency_add u v)]
  refine le_trans (le_of_eq ?_) (eLpNorm_add_le (Sobolev.weighted_measurable s u.measurable_frequency)
    (Sobolev.weighted_measurable s v.measurable_frequency) (by norm_num : (1:ℝ≥0∞) ≤ 2))
  exact eLpNorm_congr_ae (.of_forall fun _ => smul_add _ _ _)

theorem h_zero (s r : ℝ) : hSize s (0 : H r V).frequency = 0 := by
  have he : (0 : H r V).frequency =ᵐ[volume] 0 := by
    filter_upwards [Lp.coeFn_zero V 2 (volume : Measure X)] with ξ hξ
    change weight ξ ^ (-r) • (0 : L2Class 2 V) ξ = 0
    rw [hξ,Pi.zero_apply,smul_zero]
  rw [hSize_congr s he,hSize]
  simp

theorem h_scale (s : ℝ) (z : ℂ) (u : H r V) :
    hSize s (z • u).frequency = ‖z‖ₑ * hSize s u.frequency := by
  rw [hSize_congr s (Hs.frequency_smul z u),hSize,hSize,← eLpNorm_const_smul]
  exact eLpNorm_congr_ae (.of_forall fun _ => smul_comm _ _ _)

variable [CompleteSpace V]

theorem block_triangle (hq : 1 ≤ q) (u v : D T V) (j : ℕ) :
    blockSize C q (u+v) j ≤ blockSize C q u j + blockSize C q v j := by
  refine le_trans (le_of_eq ?_) (eLpNorm_add_le (block_stronglyMeasurable C j u).aestronglyMeasurable
    (block_stronglyMeasurable C j v).aestronglyMeasurable hq)
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_add u v] with t ht
  rw [ht,Pi.add_apply,Pi.add_apply,map_add]

theorem block_scale (q : ℝ≥0∞) (z : ℂ) (u : D T V) (j : ℕ) :
    blockSize C q (z • u) j = ‖z‖ₑ * blockSize C q u j := by
  unfold blockSize
  rw [← eLpNorm_const_smul]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_smul z u] with t ht
  rw [ht,Pi.smul_apply,Pi.smul_apply,map_smul]

theorem besov_triangle (hq : 1 ≤ q) (s : ℝ) (ha : 1 ≤ a) (u v : D T V) :
    besov C q s a (u+v) ≤ besov C q s a u + besov C q s a v := by
  unfold besov
  refine le_trans ?_ (eLpNorm_add_le (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable ha)
  refine eLpNorm_mono_enorm fun j => ?_
  rw [enorm_eq_self,enorm_eq_self,Pi.add_apply,← mul_add]
  exact mul_le_mul_right (block_triangle C hq u v j) _

theorem besov_zero (T : ℝ) (q : ℝ≥0∞) (s : ℝ) (a : ℝ≥0∞) :
    besov C q s a (0 : D T V) = 0 := by
  have he (j : ℕ) : blockSize C q (0 : D T V) j = 0 := by
    rw [blockSize_eq,map_zero,eLpNorm_congr_ae (Lp.coeFn_zero _ _ _),eLpNorm_zero]
  simp [besov,he]

theorem besov_scale (q : ℝ≥0∞) (s : ℝ) (a : ℝ≥0∞) (z : ℂ) (u : D T V) :
    besov C q s a (z • u) = ‖z‖ₑ * besov C q s a u := by
  unfold besov
  rw [← extended_norm_scale (measurable_of_countable _).aemeasurable]
  refine eLpNorm_congr_ae (.of_forall fun j => ?_)
  dsimp only
  rw [block_scale,mul_left_comm]

theorem spatial_triangle (u v : H r V) :
    spatialBesov C (u+v) ≤ spatialBesov C u + spatialBesov C v := by
  rw [spatialBesov,spatialBesov,spatialBesov,← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [map_add]
  exact enorm_add_le _ _

theorem spatial_scale (z : ℂ) (u : H r V) :
    spatialBesov C (z • u) = ‖z‖ₑ * spatialBesov C u := by
  simp only [spatialBesov,map_smul,enorm_smul,ENNReal.tsum_mul_left]

end Lists
end Curvature.Sharp
