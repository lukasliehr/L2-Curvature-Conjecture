import Curvature.Sequence.GlobalSobolev.Count

/-!
# Outer-ball moment estimates

Part 19, `st:initial-all:global-sobolev`. The real multiplicity
bounds the sums of second and fourth moments. On each outer set
the conversion from a fourth to a second norm costs the fourth root
of its volume, leaving precisely the factor r to the power −1/4.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Sequence.GlobalSobolev


variable {Y ι : Type*} [MeasurableSpace Y] [Countable ι] {μ : Measure Y}
    {U V : ι → Set Y} {N r S : ℝ} {F G : Y → ℝ}

theorem cover_six (μ : Measure Y) (hU : ∀ i, MeasurableSet (U i))
    (h : ∀ y, ∃ i, y ∈ U i) (hF : Measurable F) :
    eLpNorm F 6 μ ^ 6 ≤ ∑' i, eLpNorm F 6 (μ.restrict (U i)) ^ 6 := by
  have he (ν : Measure Y) : eLpNorm F 6 ν ^ 6 = ∫⁻ y, ‖F y‖ₑ ^ 6 ∂ν := by
    simpa only [Nat.cast_ofNat] using power ν F (by decide : 0 < 6)
  simp_rw [he]
  exact lintegral_cover μ (hF.enorm.pow_const _) hU h

theorem overlap_power (μ : Measure Y) (hV : ∀ i, MeasurableSet (V i))
    (h : ∀ y (J : Finset ι), (∀ i ∈ J, y ∈ V i) → (J.card : ℝ) ≤ N)
    (hF : Measurable F) {n : ℕ} (hn : 0 < n) :
    (∑' i, eLpNorm F n (μ.restrict (V i)) ^ n) ≤ ENNReal.ofReal N * eLpNorm F n μ ^ n := by
  simp_rw [fun ν => power ν F hn]
  exact lintegral_overlap_real μ (hF.enorm.pow_const _) hV h

theorem overlap_two (μ : Measure Y) (hV : ∀ i, MeasurableSet (V i)) (hN : 1 ≤ N)
    (h : ∀ y (J : Finset ι), (∀ i ∈ J, y ∈ V i) → (J.card : ℝ) ≤ N) (hF : Measurable F) :
    (∑' i, eLpNorm F 2 (μ.restrict (V i)) ^ 6) ≤ (ENNReal.ofReal (Real.sqrt N) * eLpNorm F 2 μ) ^ 6 := by
  apply raise (n := 2) (by decide) (by decide)
  rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (zero_le_one.trans hN)]
  simpa only [Nat.cast_ofNat] using overlap_power μ hV h hF (by decide : 0 < 2)

private theorem fourth_factor (hN : 1 ≤ N) (hr : 0 < r) :
    (ENNReal.ofReal r⁻¹ ^ 4 * ENNReal.ofReal (N*r^3)) * ENNReal.ofReal N =
      (ENNReal.ofReal (Real.sqrt N) * ENNReal.ofReal (r ^ (-(1/4:ℝ)))) ^ 4 := by
  have hn := zero_lt_one.trans_le hN
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),mul_pow,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_mul_natCast hr.le, show -(1/4:ℝ) * ↑(4:ℕ) = -1 by norm_num,
    Real.rpow_neg_one,show Real.sqrt N ^ 4 = N ^ 2 by
      rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt hn.le]]
  apply congrArg ENNReal.ofReal
  field_simp

omit [Countable ι] in
theorem local_four (μ : Measure Y) (hF : Measurable F) (A : Set Y) :
    eLpNorm F 2 (μ.restrict A) ^ 4 ≤ μ A * eLpNorm F 4 (μ.restrict A) ^ 4 := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2:ℝ≥0∞) ≤ 4)
    (μ := μ.restrict A) hF.aestronglyMeasurable
  norm_num only [ENNReal.toReal_ofNat, Measure.restrict_apply_univ] at h
  refine (pow_le_pow_left₀ zero_le h 4).trans_eq ?_
  rw [mul_pow,show (1/4:ℝ) = (↑(4:ℕ) : ℝ)⁻¹ by norm_num,
    ENNReal.rpow_inv_natCast_pow (by decide),mul_comm]

theorem overlap_four (hV : ∀ i, MeasurableSet (V i)) (hN : 1 ≤ N) (hr : 0 < r)
    (h : ∀ y (J : Finset ι), (∀ i ∈ J, y ∈ V i) → (J.card : ℝ) ≤ N)
    (hv : ∀ i, μ (V i) ≤ ENNReal.ofReal (N*r^3)) (hF : Measurable F) :
    (∑' i, (ENNReal.ofReal r⁻¹ * eLpNorm F 2 (μ.restrict (V i))) ^ 6) ≤
      (ENNReal.ofReal (Real.sqrt N) *
        (ENNReal.ofReal (r ^ (-(1/4:ℝ))) * eLpNorm F 4 μ)) ^ 6 := by
  apply raise (n := 4) (by decide) (by decide)
  let C := ENNReal.ofReal r⁻¹ ^ 4 * ENNReal.ofReal (N*r^3)
  have he : (∑' i, eLpNorm F 4 (μ.restrict (V i)) ^ 4) ≤ ENNReal.ofReal N * eLpNorm F 4 μ ^ 4 := by
    simpa only [Nat.cast_ofNat] using overlap_power μ hV h hF (by decide : 0 < 4)
  calc
    _ ≤ ∑' i, C * eLpNorm F 4 (μ.restrict (V i)) ^ 4 := by
      refine ENNReal.tsum_le_tsum fun i => ?_
      rw [mul_pow,show C = _ from rfl,mul_assoc]
      exact mul_le_mul_right ((local_four μ hF _).trans (mul_le_mul_left (hv i) _)) _
    _ ≤ C * (ENNReal.ofReal N * eLpNorm F 4 μ ^ 4) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right he _
    _ = _ := by
      unfold C
      rw [← mul_assoc,fourth_factor hN hr,← mul_pow,mul_assoc]

theorem combine_bounds (hU : ∀ i, MeasurableSet (U i)) (hV : ∀ i, MeasurableSet (V i))
    (hcov : ∀ y, ∃ i, y ∈ U i) (hN : 1 ≤ N) (hr : 0 < r)
    (h : ∀ y (J : Finset ι), (∀ i ∈ J, y ∈ V i) → (J.card : ℝ) ≤ N)
    (hv : ∀ i, μ (V i) ≤ ENNReal.ofReal (N*r^3)) (hF : Measurable F) (hG : Measurable G)
    (hlocal : ∀ i, eLpNorm F 6 (μ.restrict (U i)) ≤
      ENNReal.ofReal S * (eLpNorm G 2 (μ.restrict (V i)) +
        ENNReal.ofReal r⁻¹ * eLpNorm F 2 (μ.restrict (V i)))) :
    eLpNorm F 6 μ ≤ ENNReal.ofReal S * ENNReal.ofReal (Real.sqrt N) *
      (eLpNorm G 2 μ + ENNReal.ofReal r⁻¹ * eLpNorm F 2 μ) ∧
    eLpNorm F 6 μ ≤ ENNReal.ofReal S * ENNReal.ofReal (Real.sqrt N) *
      (eLpNorm G 2 μ + ENNReal.ofReal (r ^ (-(1/4:ℝ))) * eLpNorm F 4 μ) := by
  have hx := overlap_two μ hV hN h hG
  have hy : (∑' i, (ENNReal.ofReal r⁻¹ * eLpNorm F 2 (μ.restrict (V i))) ^ 6) ≤
      (ENNReal.ofReal (Real.sqrt N) * (ENNReal.ofReal r⁻¹ * eLpNorm F 2 μ)) ^ 6 := by
    simp_rw [mul_pow]
    rw [ENNReal.tsum_mul_left,mul_left_comm]
    have hu := overlap_two μ hV hN h hF
    rw [mul_pow] at hu
    exact mul_le_mul_right hu _
  constructor
  · rw [mul_assoc,mul_add]
    exact combine (cover_six μ hU hcov hF) hlocal hx hy
  · rw [mul_assoc,mul_add]
    exact combine (cover_six μ hU hcov hF) hlocal hx (overlap_four hV hN hr h hv hF)

end Curvature.Sequence.GlobalSobolev
