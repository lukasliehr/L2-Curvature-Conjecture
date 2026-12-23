import Curvature.ProductSlab.Background
import Curvature.ProductSlab.Completion
import Curvature.ProductSlab.Lengths

/-!
# Norms of finite arrays

For the energy estimate `st:bobo6:massless:energy` on the product slab. The triangle inequality
for square sums, the norms of a square sum with exponent `2q` in terms of the norms of its
entries, and the action of a skew matrix in terms of its upper entries.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal
noncomputable section

namespace Curvature.ProductSlab

variable {ι X : Type*} [Fintype ι]

/-- The triangle inequality for square sums. -/
theorem length_add_le (u v : ι → ℝ) :
    √(∑ i, (u i + v i) ^ 2) ≤ √(∑ i, u i ^ 2) + √(∑ i, v i ^ 2) := by
  have h₁ : 0 ≤ ∑ i, u i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h : ∑ i, (u i + v i) ^ 2 = ∑ i, u i ^ 2 + ∑ i, v i ^ 2 + 2 * ∑ i, u i * v i := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hd := (le_abs_self _).trans (dot_le u v)
  rw [h]
  nlinarith [Real.sq_sqrt h₁,Real.sq_sqrt h₂]

theorem length_smul (c : ℝ) (u : ι → ℝ) :
    √(∑ i, (c * u i) ^ 2) = |c| * √(∑ i, u i ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul (sq_nonneg c),Finset.mul_sum]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => mul_pow _ _ _)

/-- The square sum of the rows of a skew matrix applied to a vector. -/
theorem skew_action {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.transpose = -B)
    (v : Fin d → ℝ) : ∑ j, (∑ l, B l j * v l) ^ 2 ≤ upperSum B * ∑ l, v l ^ 2 := by
  set w : Fin d → ℝ := fun j => ∑ l, B l j * v l with hw
  have h₁ : ∑ i, ∑ j, v i * B i j * w j = ∑ j, w j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq,hw,← Finset.sum_mul]
    exact congrArg (· * _) (Finset.sum_congr rfl fun l _ => mul_comm _ _)
  have h := skew_pairing_sq hB v w
  rw [h₁] at h
  have hU := upperSum_nonneg B
  have hv : 0 ≤ ∑ l, v l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw₀ : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hw₀.eq_or_lt with h₀ | h₀
  · rw [← h₀]
    positivity
  · refine le_of_mul_le_mul_right ?_ h₀
    nlinarith [mul_nonneg hU (sq_nonneg (∑ i, v i * w i))]

section Norms

variable [MeasurableSpace X] {μ : Measure X} {u : ι → X → ℝ}

/-- The norm with exponent `2q` of a square sum is at most the square sum of the norms. -/
theorem array_square (hu : ∀ i, AEStronglyMeasurable (u i) μ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun x => √(∑ i, u i x ^ 2)) (q * 2) μ ^ 2 ≤ ∑ i, eLpNorm (u i) (q * 2) μ ^ 2 := by
  have h (f : X → ℝ) : eLpNorm (fun x => ‖f x‖ ^ 2) q μ = eLpNorm f (q * 2) μ ^ 2 := by
    have h := eLpNorm_norm_rpow (p := q) (μ := μ) f (q := 2) (by norm_num)
    rw [ENNReal.ofReal_ofNat] at h
    simpa only [Real.rpow_ofNat,ENNReal.rpow_ofNat] using h
  rw [← h]
  have he : (fun x => ‖√(∑ i, u i x ^ 2)‖ ^ 2) = ∑ i, fun x => ‖u i x‖ ^ 2 := by
    funext x
    rw [Finset.sum_apply,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs,sq_abs]
  rw [he]
  refine (eLpNorm_sum_le (fun i _ => (hu i).norm.pow 2) hq).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => h _

/-- The squared second norm of a square sum is the sum of the squared second norms. -/
theorem array_two (hu : ∀ i, AEStronglyMeasurable (u i) μ) :
    eLpNorm (fun x => √(∑ i, u i x ^ 2)) 2 μ ^ 2 = ∑ i, eLpNorm (u i) 2 μ ^ 2 := by
  simp only [TransportCap.square_norm]
  rw [← lintegral_finsetSum' _ fun i _ => (hu i).enorm.pow_const 2]
  refine lintegral_congr fun x => ?_
  have hs : 0 ≤ ∑ i, u i x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _),← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hs,ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]

/-- The norm of a square sum is at most the sum of the norms, for every exponent at least one. -/
theorem array_sum (hu : ∀ i, AEStronglyMeasurable (u i) μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => √(∑ i, u i x ^ 2)) p μ ≤ ∑ i, eLpNorm (u i) p μ := by
  have h : eLpNorm (fun x => √(∑ i, u i x ^ 2)) p μ ≤ eLpNorm (∑ i, fun x => |u i x|) p μ := by
    refine eLpNorm_mono_real fun x => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Finset.sum_apply]
    exact length_le_sum fun i => u i x
  refine h.trans ((eLpNorm_sum_le (fun i _ => (hu i).norm) hp).trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ => eLpNorm_norm _

end Norms

end Curvature.ProductSlab
