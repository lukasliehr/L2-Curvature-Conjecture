import Curvature.Showcase.Data.Weights

/-!
# The weightedSq norms of the showcase and the exterior squares of the library

For an array of functions that are smooth on `{|y| > 1}`, the square `Initial.endSquare` of the
library with the exponent `δ = w - 3/2` is the sum over the entries of the scalar squares. Each of
the two sizes is at most a constant times the other one, where the constant only depends on the
order `m`. So the square of the library is finite, or tends to zero along a filter, if and only if
this holds for the weightedSq norms of all entries in the showcase.
-/

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.Showcase

open Sobolev (axis)
open Weighted (exterior weight degree JetIndex exponent)

local notation "A" => EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- The entries of a smooth array are smooth. -/
theorem entry_smooth {F : E3 → A} (hF : ContDiffOn ℝ ∞ F (exterior 1)) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => F y (i,j)) {y | 1 < ‖y‖} :=
  (EuclideanSpace.proj (i,j) : A →L[ℝ] ℝ).contDiff.comp_contDiffOn hF

/-- The weightedSq norm only depends on the values in the end. -/
theorem weighted_congr {f g : E3 → ℝ} (h : EqOn f g {y | 1 < ‖y‖}) (m : ℕ) (w : ℤ) :
    weightedSq m w f = weightedSq m w g := by
  refine Finset.sum_congr rfl fun j _ => setLIntegral_congr_fun isOpen_end.measurableSet
    fun y hy => ?_
  have he : f =ᶠ[𝓝 y] g := h.eventuallyEq_of_mem (isOpen_end.mem_nhds hy)
  simp only [(he.iteratedFDeriv ℝ j).eq_of_nhds]

/-- A constant for both comparisons. It only depends on the order. -/
def endConstant (m : ℕ) : ℝ≥0∞ := max (Fintype.card (JetIndex m)) ((m + 1) * 9 ^ m : ℕ)

theorem endConstant_ne_top (m : ℕ) : endConstant m ≠ ⊤ := by
  simp only [endConstant, ne_eq, max_eq_top, ENNReal.natCast_ne_top, or_self, not_false_eq_true]

/-- The exponent of the library for the metric, where `m = 2` and `w = 1`. -/
theorem metric_exponent : (-1 / 2 : ℝ) = ((1 : ℤ) : ℝ) - 3 / 2 := by norm_num

/-- The exponent of the library for the second form, where `m = 1` and `w = 0`. -/
theorem second_exponent : (-3 / 2 : ℝ) = ((0 : ℤ) : ℝ) - 3 / 2 := by norm_num

section Square

variable {F : E3 → A} (hF : ContDiffOn ℝ ∞ F (exterior 1)) (m : ℕ) {w : ℤ} {δ : ℝ}
  (hδ : δ = w - 3 / 2)

include hF hδ in
/-- The exterior square of the library is the sum of the scalar squares of the entries. -/
theorem endSquare_eq_sum :
    Initial.endSquare m δ F = ∑ i, ∑ j, partialSquare m w fun y => F y (i,j) := by
  have hm (α : JetIndex m) (i j : Fin 3) := partialPart_measurable (entry_smooth hF i j) w α.val
  have hs (α : JetIndex m) (y : E3) :
      weight y ^ (2 * exponent δ α.val) = (1 + ‖y‖ ^ 2) ^ ((degree α.val : ℤ) - w) := by
    rw [← weight_rpow, exponent, hδ]
    push_cast
    ring_nf
  have he (α : JetIndex m) : ∫⁻ x, ENNReal.ofReal (weight x ^ (2 * exponent δ α.val) *
        ∑ i : Fin 3, ∑ j : Fin 3, |Mixed.derivs axis α.val (fun y => F y (i,j)) x| ^ 2)
          ∂Weighted.vol (exterior 1) =
      ∑ i, ∑ j, partialPart w α.val fun y => F y (i,j) := by
    simp only [partialPart]
    simp_rw [← lintegral_finsetSum' Finset.univ fun j _ => hm α _ j]
    rw [← lintegral_finsetSum' Finset.univ fun i _ =>
      Finset.aemeasurable_fun_sum Finset.univ fun j _ => hm α i j]
    refine lintegral_congr fun y => ?_
    have hw : (0 : ℝ) ≤ (1 + ‖y‖ ^ 2) ^ ((degree α.val : ℤ) - w) := zpow_nonneg (by positivity) _
    simp_rw [hs, Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg hw (sq_nonneg _)]
    exact Finset.sum_congr rfl fun i _ =>
      ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hw (sq_nonneg _)
  simp only [Initial.endSquare, he, partialSquare]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

include hF hδ in
/-- The weightedSq norm of an entry is at most a constant times the square of the library. -/
theorem weighted_entry_le (i j : Fin 3) :
    weightedSq m w (fun y => F y (i,j)) ≤ endConstant m * Initial.endSquare m δ F := by
  refine (weighted_le (entry_smooth hF i j) m w).trans (mul_le_mul' (le_max_right _ _) ?_)
  rw [endSquare_eq_sum hF m hδ]
  exact (Finset.single_le_sum_of_canonicallyOrdered
    (f := fun j => partialSquare m w fun y => F y (i,j)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum_of_canonicallyOrdered
      (f := fun i => ∑ j, partialSquare m w fun y => F y (i,j)) (Finset.mem_univ i))

include hF hδ in
/-- The square of the library is at most a constant times the sum of the norms of the entries. -/
theorem endSquare_le_weighted :
    Initial.endSquare m δ F ≤ endConstant m * ∑ i, ∑ j, weightedSq m w fun y => F y (i,j) := by
  rw [endSquare_eq_sum hF m hδ]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (partialSquare_le (entry_smooth hF i j) m w).trans (mul_le_mul_left (le_max_left _ _) _)

include hF hδ in
theorem endSquare_lt_top_iff :
    Initial.endSquare m δ F < ⊤ ↔ ∀ i j, weightedSq m w (fun y => F y (i,j)) < ⊤ := by
  constructor
  · exact fun h i j => (weighted_entry_le hF m hδ i j).trans_lt
      (ENNReal.mul_lt_top (endConstant_ne_top m).lt_top h)
  · exact fun h => (endSquare_le_weighted hF m hδ).trans_lt
      (ENNReal.mul_lt_top (endConstant_ne_top m).lt_top
        (ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ => h i j))

end Square

section Limits

variable {ι : Type*} {l : Filter ι} {F : ι → E3 → A} {G : E3 → A} (m : ℕ) {w : ℤ} {δ : ℝ}

/-- Convergence to zero of the squares is convergence to zero of the norms of all entries. -/
theorem tendsto_endSquare_iff (hF : ∀ᶠ s in l, ContDiffOn ℝ ∞ (F s) (exterior 1))
    (hδ : δ = w - 3 / 2) :
    Tendsto (fun s => Initial.endSquare m δ (F s)) l (𝓝 0) ↔
      ∀ i j, Tendsto (fun s => weightedSq m w fun y => F s y (i,j)) l (𝓝 0) := by
  have hC := endConstant_ne_top m
  constructor
  · intro h i j
    have h' := ENNReal.Tendsto.const_mul h (.inr hC)
    rw [mul_zero] at h'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
      (.of_forall fun _ => zero_le) (hF.mono fun s hs => weighted_entry_le hs m hδ i j)
  · intro h
    have h' := ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => h i j) (.inr hC)
    simp only [Finset.sum_const_zero, mul_zero] at h'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
      (.of_forall fun _ => zero_le) (hF.mono fun s hs => endSquare_le_weighted hs m hδ)

/-- The same for the distance to a fixed smooth array, entry by entry. -/
theorem tendsto_endSquare_sub_iff (hF : ∀ᶠ s in l, ContDiffOn ℝ ∞ (F s) (exterior 1))
    (hG : ContDiffOn ℝ ∞ G (exterior 1)) (hδ : δ = w - 3 / 2) :
    Tendsto (fun s => Initial.endSquare m δ (F s - G)) l (𝓝 0) ↔
      ∀ i j, Tendsto (fun s => weightedSq m w fun y => F s y (i,j) - G y (i,j)) l (𝓝 0) :=
  tendsto_endSquare_iff m (F := fun s => F s - G) (hF.mono fun _ hs => hs.sub hG) hδ

end Limits

end Curvature.Showcase
