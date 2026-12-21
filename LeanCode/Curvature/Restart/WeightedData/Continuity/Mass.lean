import Curvature.Restart.WeightedData.Continuity.Tail
import Curvature.Restart.WeightedData.Norms
import Curvature.Weighted.Products.Basic

/-!
# Comparing exterior square masses with the two weighted norms

Each ordered pair occurs in the Hessian array. Its factor of one
half belongs in the square mass of the evolved fields, while the
Sobolev norms count each multi-index once. The comparisons are
valid even before finiteness is known.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior.Continuity

open Weighted (orderedAt ordered_weight_comparison)

variable {r : ℝ} {u k : X → Mat}

def square (u k : X → Mat) (x : X) : ℝ :=
  (weight x)⁻¹ ^ 2 * ‖u x‖ ^ 2 + ‖D 1 u x‖ ^ 2 +
    weight x ^ 2 * ‖D 2 u x‖ ^ 2 / 4 + (‖k x‖ ^ 2 + weight x ^ 2 * ‖D 1 k x‖ ^ 2)

theorem square_nonneg (u k : X → Mat) (x : X) : 0 ≤ square u k x := by
  unfold square
  positivity

private def total (m : ℕ) (δ : ℝ) (u : X → Mat) (x : X) : ℝ :=
  ∑ j : Fin (m+1), (weight x ^ ((j.val : ℝ) - δ - 3/2)) ^ 2 * ‖D j.val u x‖ ^ 2

private theorem total_nonneg (m : ℕ) (δ : ℝ) (u : X → Mat) (x : X) :
    0 ≤ total m δ u x := Finset.sum_nonneg fun _ _ => by positivity

private theorem total_continuous (hu : ContDiffOn ℝ ∞ u (exterior r)) (m : ℕ) (δ : ℝ) :
    ContinuousOn (total m δ u) (exterior r) := by
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact ((((Weighted.weight_smooth.continuous.continuousOn).rpow_const
    (fun x _ => .inl (Weighted.weight_pos x).ne')).pow 2).mul
      ((D_continuous hu j.val).norm.pow 2))

private theorem total_eq (hu : ContDiffOn ℝ ∞ u (exterior r)) (m : ℕ) (δ : ℝ) :
    orderedAt weight (exterior r) m δ u ^ 2 = outer r (total m δ u) := by
  let F (j : Fin (m+1)) (x : X) :=
    (weight x ^ ((j.val : ℝ) - δ - 3/2)) ^ 2 * ‖D j.val u x‖ ^ 2
  have hm (j : Fin (m+1)) (_ : j ∈ Finset.univ) :
      AEMeasurable (fun x => ENNReal.ofReal (F j x)) (vol (exterior r)) := by
    have hc : ContinuousOn (F j) (exterior r) :=
      (((Weighted.weight_smooth.continuous.continuousOn).rpow_const
        (fun x _ => .inl (Weighted.weight_pos x).ne')).pow 2).mul
          ((D_continuous hu j.val).norm.pow 2)
    exact (hc.aestronglyMeasurable (exterior r).isOpen.measurableSet).aemeasurable.ennreal_ofReal
  rw [orderedAt,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]
  have he (x : X) : ENNReal.ofReal (total m δ u x) =
      ∑ j : Fin (m+1), ENNReal.ofReal (F j x) :=
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
  unfold outer
  simp_rw [he]
  rw [lintegral_finsetSum' _ hm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Weighted.eLpNorm_two_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [D_ae hu j.val] with x hx
  dsimp only [F]
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (Weighted.weight_pos x).le _),mul_pow,hx]

private theorem both_eq (hu : ContDiffOn ℝ ∞ u (exterior r))
    (hk : ContDiffOn ℝ ∞ k (exterior r)) :
    orderedAt weight (exterior r) 2 (-1/2) u ^ 2 +
      orderedAt weight (exterior r) 1 (-3/2) k ^ 2 =
        outer r (fun x => total 2 (-1/2) u x + total 1 (-3/2) k x) := by
  have hm := ((total_continuous hu 2 (-1/2)).aestronglyMeasurable (μ := volume)
    (exterior r).isOpen.measurableSet).aemeasurable.ennreal_ofReal
  rw [total_eq hu,total_eq hk,outer,outer,← lintegral_add_left' hm]
  exact lintegral_congr fun _ =>
    (ENNReal.ofReal_add (total_nonneg ..) (total_nonneg ..)).symm

private theorem both_le (u k : X → Mat) (x : X) :
    square u k x ≤ total 2 (-1/2) u x + total 1 (-3/2) k x ∧
    total 2 (-1/2) u x + total 1 (-3/2) k x ≤ 4 * square u k x := by
  have h0 (f : X → Mat) : ‖D 0 f x‖ ^ 2 = ‖f x‖ ^ 2 := by
    rw [D_sq,Fintype.sum_unique,D_zero]
  unfold total
  rw [Fin.sum_univ_three,Fin.sum_univ_two]
  norm_num [Real.rpow_neg_one]
  let T := (weight x ^ 2)⁻¹ * ‖D 0 u x‖ ^ 2 + ‖D 1 u x‖ ^ 2 + weight x ^ 2 * ‖D 2 u x‖ ^ 2 +
    (‖D 0 k x‖ ^ 2 + weight x ^ 2 * ‖D 1 k x‖ ^ 2)
  change square u k x ≤ T ∧ T ≤ 4 * square u k x
  unfold T square
  rw [h0 u,h0 k,inv_pow]
  constructor <;> linarith only [mul_nonneg (inv_nonneg.mpr (sq_nonneg (weight x))) (sq_nonneg ‖u x‖),
    sq_nonneg ‖D 1 u x‖,mul_nonneg (sq_nonneg (weight x)) (sq_nonneg ‖D 2 u x‖),
    sq_nonneg ‖k x‖,mul_nonneg (sq_nonneg (weight x)) (sq_nonneg ‖D 1 k x‖)]

private theorem ordered_bounds (hu : ContDiffOn ℝ ∞ u (exterior r)) (m : ℕ) (δ : ℝ) :
    weightedNorm (exterior r) m δ u ^ 2 ≤ orderedAt weight (exterior r) m δ u ^ 2 ∧
    orderedAt weight (exterior r) m δ u ^ 2 ≤
      m.factorial * weightedNorm (exterior r) m δ u ^ 2 := by
  have hs := Weighted.classical_localSobolev
    (hu.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))
  obtain ⟨hl,hh⟩ := ordered_weight_comparison hs δ
  refine ⟨pow_le_pow_left₀ zero_le hl 2,(pow_le_pow_left₀ zero_le hh 2).trans_eq ?_⟩
  rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity),
    ENNReal.ofReal_natCast]

theorem square_bounds (hu : ContDiffOn ℝ ∞ u (exterior r))
    (hk : ContDiffOn ℝ ∞ k (exterior r)) :
    weightedNorm (exterior r) 2 (-1/2) u ^ 2 + weightedNorm (exterior r) 1 (-3/2) k ^ 2 ≤
      4 * outer r (square u k) ∧
    outer r (square u k) ≤ 2 *
      (weightedNorm (exterior r) 2 (-1/2) u ^ 2 + weightedNorm (exterior r) 1 (-3/2) k ^ 2) := by
  obtain ⟨h₁,h₂⟩ := ordered_bounds hu 2 (-1/2)
  obtain ⟨h₃,h₄⟩ := ordered_bounds hk 1 (-3/2)
  constructor
  · refine (add_le_add h₁ h₃).trans ?_
    rw [both_eq hu hk,outer,outer,← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (both_le u k x).2).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  · have hh := add_le_add h₂ h₄
    rw [both_eq hu hk] at hh
    refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (both_le u k x).1) (hh.trans ?_)
    rw [mul_add]
    refine add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_left ?_ _) <;>
      norm_num [Nat.factorial]

end Curvature.Restart.Exterior.Continuity
