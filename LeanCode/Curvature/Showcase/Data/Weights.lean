import Curvature.Showcase.Interface
import Curvature.Introduction.Development.Atlas.Weights
import Mathlib.Algebra.Order.Chebyshev

/-!
# The weightedSq norms of the showcase and of the library

The showcase takes the operator norms of the iterated derivatives `∂ʲ f`, the library the sum over
all multi-indices of the classical partials. For a function that is smooth on `{|y| > 1}` each of
the two squares is at most a numerical constant times the other one: a partial is a value of `∂ʲ f`
on unit vectors, and the operator norm is at most the sum of the values on the coordinate axes.
Finiteness and convergence to zero are therefore the same for both.
-/

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.Showcase

open Sobolev (axis coordinateDirections multiplicity)
open Weighted (weight degree JetIndex Index)

section Pointwise

variable {U : Set E3} {f : E3 → ℝ} {x : E3}

/-- A classical partial derivative is a value of the iterated derivative on unit vectors. -/
theorem partial_le_jet (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (α : Index) (hx : x ∈ U) :
    |Mixed.derivs axis α f x| ≤ ‖iteratedFDeriv ℝ (degree α) f x‖ := by
  have hl : (coordinateDirections α).length = degree α := Sobolev.coordinateDirections_length α
  have hd : ContDiffOn ℝ (coordinateDirections α).length f U :=
    hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  have he := Sobolev.directional_eq_iteratedFDeriv hU hd le_rfl (coordinateDirections α).get hx
  rw [List.ofFn_get] at he
  rw [Mixed.derivs_axis, he, ← hl, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_))
  have hi := List.get_mem (coordinateDirections α) i
  simp only [coordinateDirections, List.mem_flatMap, List.mem_replicate] at hi
  obtain ⟨j, _, _, hj⟩ := hi
  rw [show (coordinateDirections α).get i = EuclideanSpace.single j 1 from hj]
  simp

/-- The operator norm of the iterated derivative is at most the sum of all ordered partials. -/
theorem jet_le_partials (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ j f x‖ ≤
      ∑ v : Fin j → Fin 3, |Mixed.derivs axis (multiplicity (List.ofFn v)) f x| := by
  have hd : ContDiffOn ℝ j f U := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  refine (Sobolev.opNorm_le_sum_coords _).trans_eq (Finset.sum_congr rfl fun v _ => ?_)
  have he := Sobolev.directional_eq_iteratedFDeriv hU hd le_rfl (axis ∘ v) hx
  dsimp only at he
  rw [Mixed.derivs_axis, ← he, Real.norm_eq_abs, ← List.map_ofFn]
  exact congrArg abs (Sobolev.directional_perm hU hd (by simp)
    (Sobolev.coordinateDirections_perm (List.ofFn v)) hx)

theorem jet_sq_le (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤
      3 ^ j * ∑ v : Fin j → Fin 3, |Mixed.derivs axis (multiplicity (List.ofFn v)) f x| ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (jet_le_partials hU hf j hx) 2).trans ?_
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin j → Fin 3)))
    (f := fun v => |Mixed.derivs axis (multiplicity (List.ofFn v)) f x|)
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using h

end Pointwise

/-- The weight of the library is the root of the weight of the showcase. -/
theorem weight_rpow (x : E3) (k : ℤ) : weight x ^ (2 * (k : ℝ)) = (1 + ‖x‖ ^ 2) ^ k := by
  have h₀ : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by positivity
  rw [weight, Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt h₀, Real.rpow_intCast]

/-- The integral of the square of the partial derivative `∂^α f`, with the weight of its order. -/
def partialPart (w : ℤ) (α : Index) (f : E3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in {y : E3 | 1 < ‖y‖},
    .ofReal ((1 + ‖y‖ ^ 2) ^ ((degree α : ℤ) - w) * |Mixed.derivs axis α f y| ^ 2)

/-- The summand of order `j` in the weightedSq norm of the showcase. -/
def orderPart (w : ℤ) (j : ℕ) (f : E3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in {y : E3 | 1 < ‖y‖},
    .ofReal ((1 + ‖y‖ ^ 2) ^ ((j : ℤ) - w) * ‖iteratedFDeriv ℝ j f y‖ ^ 2)

/-- The scalar square of the library: the sum over all multi-indices of order at most `m`. -/
def partialSquare (m : ℕ) (w : ℤ) (f : E3 → ℝ) : ℝ≥0∞ := ∑ α : JetIndex m, partialPart w α.val f

theorem weighted_eq_sum (m : ℕ) (w : ℤ) (f : E3 → ℝ) :
    weightedSq m w f = ∑ j ∈ Finset.range (m + 1), orderPart w j f := rfl

section Integrals

variable {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f {y | 1 < ‖y‖}) (m : ℕ) (w : ℤ)

theorem isOpen_end : IsOpen {y : E3 | 1 < ‖y‖} := isOpen_lt continuous_const continuous_norm

include hf in
theorem partialPart_measurable (α : Index) : AEMeasurable (fun y : E3 =>
      ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ ((degree α : ℤ) - w) * |Mixed.derivs axis α f y| ^ 2))
    (volume.restrict {y : E3 | 1 < ‖y‖}) := by
  have hw : Continuous fun y : E3 => (1 + ‖y‖ ^ 2) ^ ((degree α : ℤ) - w) :=
    (continuous_const.add (continuous_norm.pow 2)).zpow₀ _ fun y =>
      .inl (show (1 + ‖y‖ ^ 2 : ℝ) ≠ 0 by positivity)
  exact ((hw.continuousOn.mul ((Mixed.smooth_derivs axis hf isOpen_end α).continuousOn.abs.pow
    2)).aemeasurable isOpen_end.measurableSet).ennreal_ofReal

include hf in
theorem partialPart_le (α : Index) : partialPart w α f ≤ orderPart w (degree α) f := by
  refine setLIntegral_mono' isOpen_end.measurableSet fun y hy => ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (partial_le_jet isOpen_end hf α hy) 2) (zpow_nonneg (by positivity) _)

private theorem degree_word {j : ℕ} (v : Fin j → Fin 3) :
    degree (multiplicity (List.ofFn v)) = j := by
  have h := (Sobolev.coordinateDirections_perm (List.ofFn v)).length_eq
  rw [List.length_map, List.length_ofFn, Sobolev.coordinateDirections_length] at h
  exact h.symm

include hf in
theorem orderPart_le (j : ℕ) : orderPart w j f ≤
    3 ^ j * ∑ v : Fin j → Fin 3, partialPart w (multiplicity (List.ofFn v)) f := by
  have hm (v : Fin j → Fin 3) := partialPart_measurable hf w (multiplicity (List.ofFn v))
  simp only [partialPart, degree_word] at hm ⊢
  rw [← lintegral_finsetSum' _ fun v _ => hm v, ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_mono' isOpen_end.measurableSet fun y hy => ?_
  have hw : (0 : ℝ) ≤ (1 + ‖y‖ ^ 2) ^ ((j : ℤ) - w) := zpow_nonneg (by positivity) _
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg hw (sq_nonneg _),
    show (3 : ℝ≥0∞) ^ j = ENNReal.ofReal (3 ^ j) by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_mul (by positivity), ← Finset.mul_sum, mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (jet_sq_le isOpen_end hf j hy) hw)

include hf in
/-- The square over the partials is at most a numerical constant times the norm of the showcase. -/
theorem partialSquare_le :
    partialSquare m w f ≤ Fintype.card (JetIndex m) * weightedSq m w f := by
  rw [partialSquare, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => (partialPart_le hf w α.val).trans ?_
  exact Finset.single_le_sum_of_canonicallyOrdered (f := fun j => orderPart w j f)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Weighted.mem_indices.mp α.property)))

include hf in
/-- The norm of the showcase is at most a numerical constant times the square over the partials. -/
theorem weighted_le : weightedSq m w f ≤ ((m + 1) * 9 ^ m : ℕ) * partialSquare m w f := by
  rw [weighted_eq_sum, ← nsmul_eq_mul, mul_smul]
  refine (Finset.sum_le_card_nsmul _ _ (9 ^ m • partialSquare m w f) fun j hj => ?_).trans_eq
    (by rw [Finset.card_range])
  have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hs : ∑ v : Fin j → Fin 3, partialPart w (multiplicity (List.ofFn v)) f ≤
      3 ^ j * partialSquare m w f := by
    refine (Finset.sum_le_card_nsmul _ _ (partialSquare m w f) fun v _ => ?_).trans_eq ?_
    · exact Finset.single_le_sum_of_canonicallyOrdered (s := Finset.univ)
        (f := fun α : JetIndex m => partialPart w α.val f)
        (i := ⟨_, Weighted.mem_indices.mpr ((degree_word v).trans_le hj')⟩) (Finset.mem_univ _)
    · simp [nsmul_eq_mul]
  calc orderPart w j f ≤ 3 ^ j * (3 ^ j * partialSquare m w f) :=
        (orderPart_le hf w j).trans (mul_le_mul_right hs _)
    _ = 9 ^ j * partialSquare m w f := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
    _ ≤ 9 ^ m * partialSquare m w f :=
        mul_le_mul_left (pow_le_pow_right₀ (by norm_num) hj') _
    _ = 9 ^ m • partialSquare m w f := by simp [nsmul_eq_mul]

end Integrals

end Curvature.Showcase
