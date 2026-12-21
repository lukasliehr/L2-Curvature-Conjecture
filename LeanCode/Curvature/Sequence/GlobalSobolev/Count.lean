import Curvature.Calculus.Overlap
import Curvature.Measure.ExtendedHolder
import Curvature.Sequence.Holder

/-!
# Sixth norms on countable families

For `st:initial-all:global-sobolev`, the extended norm on counting
measure allows infinite sums and the empty family. A bound on the
second or fourth moment controls the sixth norm with constant one.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Sequence.GlobalSobolev


variable {ι : Type*}

theorem power {Y E : Type*} [MeasurableSpace Y] [ENorm E]
    (μ : Measure Y) (f : Y → E) {n : ℕ} (hn : 0 < n) :
    eLpNorm f n μ ^ n = ∫⁻ y, ‖f y‖ₑ ^ n ∂μ := by
  simpa only [ENNReal.coe_natCast,NNReal.coe_natCast,ENNReal.rpow_natCast] using
    eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := (n : NNReal))
      (by exact_mod_cast hn.ne')

theorem le_of_power {a b : ℝ≥0∞} {n : ℕ} (hn : 0 < n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  rw [← ENNReal.rpow_le_rpow_iff (by exact_mod_cast hn : 0 < (n : ℝ)),
    ENNReal.rpow_natCast,ENNReal.rpow_natCast]
  exact h

theorem raise {f : ι → ℝ≥0∞} {B : ℝ≥0∞} {n : ℕ} (hn : 0 < n) (hn' : n ≤ 6)
    (h : ∑' i, f i ^ n ≤ B ^ n) :
    ∑' i, f i ^ 6 ≤ B ^ 6 := by
  have hb (i) : f i ≤ B := le_of_power hn ((ENNReal.le_tsum (f := fun j => f j ^ n) i).trans h)
  calc
    _ ≤ ∑' i, B ^ (6-n) * f i ^ n := by
      refine ENNReal.tsum_le_tsum fun i => ?_
      simpa only [← pow_add,Nat.sub_add_cancel hn'] using
        mul_le_mul_left (pow_le_pow_left₀ (zero_le : 0 ≤ f i) (hb i) (6-n)) (f i ^ n)
    _ ≤ B ^ 6 := by
      rw [ENNReal.tsum_mul_left]
      exact (mul_le_mul_right h _).trans_eq (by rw [← pow_add,Nat.sub_add_cancel hn'])

private theorem sixth_count [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (f : ι → ℝ≥0∞) : eLpNorm f 6 Measure.count ^ 6 = ∑' i, f i ^ 6 := by
  have h := power Measure.count f (by decide : 0 < 6)
  simpa only [Nat.cast_ofNat,lintegral_count,enorm_eq_self] using h

theorem combine [Countable ι] {x y z : ι → ℝ≥0∞} {B C S L : ℝ≥0∞}
    (hl : L ^ 6 ≤ ∑' i, z i ^ 6)
    (hz : ∀ i, z i ≤ S * (x i + y i))
    (hx : ∑' i, x i ^ 6 ≤ B ^ 6) (hy : ∑' i, y i ^ 6 ≤ C ^ 6) :
    L ≤ S * (B + C) := by
  letI : MeasurableSpace ι := ⊤
  have h₁ : L ≤ eLpNorm z 6 Measure.count :=
    le_of_power (by decide : 0 < 6) (hl.trans_eq (sixth_count z).symm)
  have h₂ : eLpNorm x 6 Measure.count ≤ B :=
    le_of_power (by decide : 0 < 6) ((sixth_count x).trans_le hx)
  have h₃ : eLpNorm y 6 Measure.count ≤ C :=
    le_of_power (by decide : 0 < 6) ((sixth_count y).trans_le hy)
  refine h₁.trans ?_
  have hle : eLpNorm z 6 Measure.count ≤ eLpNorm (fun i => S * (x+y) i) 6 Measure.count :=
    eLpNorm_mono_enorm (fun i => by simp only [enorm_eq_self]; exact hz i)
  rw [extended_norm_scale (measurable_of_countable _).aemeasurable S 6] at hle
  exact hle.trans (mul_le_mul_right ((eLpNorm_add_le
    (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable (by norm_num : 1 ≤ (6:ℝ≥0∞))).trans
      (add_le_add h₂ h₃)) _)

end Curvature.Sequence.GlobalSobolev
