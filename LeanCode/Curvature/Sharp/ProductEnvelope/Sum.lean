import Curvature.Sharp.ProductEnvelope.Weights

/-!
# Summing the weighted product estimate

Sum each input in L² while keeping the output block fixed. The
continuous bilinear product into L¹ and the bounded block there permit
both limits before the final counting sum.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.ProductEnvelope
open Fractional (coeffs mass)
open Sequence (ellTwo)
open Sobolev (L2Class Hs)

variable {a b r : ℝ} (C : Cutoff)

theorem sum_bound {u : ℕ → Plane} {z : Plane} (hu : HasSum u z)
    (L : Plane →L[ℂ] Plane) {s : ℝ} {A : ℕ → ℝ≥0∞}
    (h : ∀ j, ENNReal.ofReal s * ‖L (u j)‖ₑ ≤ A j) :
    ENNReal.ofReal s * ‖L z‖ₑ ≤ ∑' j, A j := by
  have ht := hu.map L L.continuous
  have hc := (ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top (r := s))).continuousAt.tendsto.comp
    (continuous_enorm.continuousAt.tendsto.comp ht)
  refine le_of_tendsto hc (.of_forall fun J => ?_)
  refine (mul_le_mul_right (enorm_sum_le _ _) (ENNReal.ofReal s)).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun j _ => h j)).trans (ENNReal.sum_le_tsum J)

def weightedSize (C : Cutoff) (s : ℝ) (u : H (-2) ℂ) :=
  ∑' j, ENNReal.ofReal (scale j ^ s) * ‖block C j u‖ₑ

theorem block_bound (ha : a ∈ Icc (1/2:ℝ) 1) (hb : b ∈ Icc (1/2:ℝ) 1)
    (hr : r = (a-1/2)/2 + (b-1/2)/2) (v w : Plane) (k : ℕ) :
    ENNReal.ofReal (scale k ^ r) * ‖block C k (l1 ℂ (multiply v w))‖ₑ ≤
      ENNReal.ofReal (constant 1) * (∑' l, factor C a v k l) * (∑' m, factor C b w k m) := by
  let L : L1Class ℂ →L[ℂ] Plane := block C k ∘L l1 ℂ
  rw [← ENNReal.tsum_mul_left]
  refine sum_bound (project_hasSum C w) (L ∘L multiply v) (fun m => ?_)
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
  exact sum_bound (project_hasSum C v) (L ∘L multiply.flip (project C m w))
    (fun l => weighted C ha hb hr v w k l m)

theorem sum_bound_plane (ha : a ∈ Icc (1/2:ℝ) 1) (hb : b ∈ Icc (1/2:ℝ) 1)
    (hr : r = (a-1/2)/2 + (b-1/2)/2) (v w : Plane) :
    weightedSize C r (l1 ℂ (multiply v w)) ≤
      ENNReal.ofReal (constant 1) * ENNReal.ofReal (mass (3/4)) ^ 2 *
        ellTwo (coeffs C a v) * ellTwo (coeffs C b w) := by
  refine (ENNReal.tsum_le_tsum (block_bound C ha hb hr v w)).trans ?_
  simp_rw [mul_assoc (ENNReal.ofReal (constant 1))]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (sum_two _ _) _

theorem sum_bound_Hs (ha : a ∈ Icc (1/2:ℝ) 1) (hb : b ∈ Icc (1/2:ℝ) 1)
    (hr : r = (a-1/2)/2 + (b-1/2)/2) (v : H a ℂ) (w : H b ℂ) (ha' : 0 ≤ a) (hb' : 0 ≤ b) :
    weightedSize C r (l1 ℂ (multiply (Hs.physical ha' v) (Hs.physical hb' w))) ≤
      ENNReal.ofReal (constant 1 * mass (3/4) ^ 2 * (14:ℝ)^(a+b)) * ‖v‖ₑ * ‖w‖ₑ := by
  refine (sum_bound_plane C ha hb hr _ _).trans ((mul_le_mul'
    (mul_le_mul_right (square_upper C ha' _) _) (square_upper C hb' _)).trans_eq ?_)
  have hp := constant_pos 1
  have hq := Fractional.mass_pos (by constructor <;> norm_num : (3/4:ℝ) ∈ Ioo (0:ℝ) 1)
  rw [hSize_congr a (Hs.fourier_physical ha' v),hSize_congr b (Hs.fourier_physical hb' w),
    hSize_frequency,hSize_frequency,Real.rpow_add (by norm_num : (0:ℝ) < 14),
    ENNReal.ofReal_mul (mul_nonneg hp.le (sq_nonneg _)),ENNReal.ofReal_mul hp.le,
    ENNReal.ofReal_pow hq.le,ENNReal.ofReal_mul (by positivity : 0 ≤ (14:ℝ)^a)]
  ring

theorem square_lower (hr : 0 ≤ r) (u : H (-2) ℂ) :
    hSize r u.frequency ≤ ENNReal.ofReal (√2 * (14:ℝ)^r) * weightedSize C r u := by
  have he : (√2 * (14:ℝ)^r)^2 * (1/2 * (14:ℝ)^(-2*|r|)) = 1 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hr,
      sq ((14:ℝ)^r),← Real.rpow_add (by norm_num),← two_mul,neg_mul,
      Real.rpow_neg (by norm_num)]
    field_simp
  have hu : squareSum C r u ≤ weightedSize C r u ^ 2 := by
    rw [squareSum,weightedSize,sq,← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum (fun j => ?_)
    rw [two_mul,Real.rpow_add (scale_pos j),ENNReal.ofReal_mul
      (Real.rpow_pos_of_pos (scale_pos j) _).le,sq]
    exact (le_of_eq (by ring : _ = (ENNReal.ofReal (scale j ^ r) * ‖block C j u‖ₑ) *
      (ENNReal.ofReal (scale j ^ r) * ‖block C j u‖ₑ))).trans
      (mul_le_mul_right (ENNReal.le_tsum j) _)
  apply (ENNReal.strictMono_rpow_of_pos (by norm_num : (0:ℝ) < 2)).le_iff_le.mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,mul_pow]
  refine le_trans ?_ (mul_le_mul_right ((square_sum C r u).1.trans hu)
    (ENNReal.ofReal (√2 * (14:ℝ)^r)^2))
  rw [← mul_assoc,← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (sq_nonneg _),
    he,ENNReal.ofReal_one,one_mul]

end Curvature.Sharp.ProductEnvelope
