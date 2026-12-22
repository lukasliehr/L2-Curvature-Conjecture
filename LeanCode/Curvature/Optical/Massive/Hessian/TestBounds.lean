import Curvature.Optical.Massive.Graph.Perturbation.Tests

/-!
# Compact test bounds for differentiation with smooth coefficients

On each compact set multiplication by a smooth function preserves
the test order. A Cartesian derivative raises that order by one.
These statements let the connection act on genuine distribution
classes even when the input derivative has no function representative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.Massive.Hessian

open Sharp (X)
open Sobolev Sobolev.VectorDistribution
open Graph.Perturbation (test test_apply test_derivative)

def word (α : MultiIndex 2) : List (Fin 2) :=
  (List.finRange 2).flatMap fun i => List.replicate (α i) i

theorem word_map (α : MultiIndex 2) : (word α).map axis = coordinateDirections α := by
  simp [word, coordinateDirections, List.map_flatMap, axis]

theorem word_length (α : MultiIndex 2) : (word α).length = ∑ i, α i := by
  rw [← coordinateDirections_length, ← word_map, List.length_map]

theorem word_bound (l : List (Fin 2)) (φ : Test 2 ℂ) :
    testSup (testD (l.map axis) φ) ≤ testSize l.length φ := by
  have hp := coordinateDirections_perm l
  have he : testD (l.map axis) φ = testD (coordinateDirections (multiplicity l)) φ := by
    have hc : ContDiffOn ℝ l.length φ univ :=
      (φ.contDiff.of_le (by exact_mod_cast (le_top : (l.length : ℕ∞) ≤ ⊤))).contDiffOn
    ext x
    rw [← directional_testD, ← directional_testD]
    exact directional_perm isOpen_univ hc (by simp) hp (mem_univ x)
  rw [he]
  have hm : multiplicity l ∈ indices 2 l.length := by
    rw [mem_indices, ← coordinateDirections_length, ← hp.length_eq, List.length_map]
  exact Finset.single_le_sum (f := fun α => testSup (testD (coordinateDirections α) φ))
    (fun _ _ => testSup_nonneg _) hm

def count (k : ℕ) : ℝ := (indices 2 k).card

theorem count_nonneg (k : ℕ) : 0 ≤ count k := Nat.cast_nonneg _

theorem test_axis_bound (i : Fin 2) (k : ℕ) (φ : Test 2 ℂ) :
    testSize k (testD [axis i] φ) ≤ count k * testSize (k+1) φ := by
  unfold count
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun α hα => ?_
  have he := word_bound (word α ++ [i]) φ
  rw [List.map_append, word_map, List.map_singleton, testD_append, List.length_append,
    List.length_singleton, word_length] at he
  exact he.trans (testSize_mono (Nat.add_le_add_right (mem_indices.mp hα) _) _)

variable {m : X → ℝ} (hm : ContDiff ℝ ∞ m)

theorem test_support (φ : Test 2 ℂ) : tsupport (test hm φ) ⊆ tsupport φ := by
  apply closure_mono
  apply Function.support_subset_iff'.mpr
  intro x hx
  rw [test_apply, Function.notMem_support.mp hx, mul_zero]

theorem test_word_product (K : Set X) (hK : IsCompact K) (l : List (Fin 2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : Test 2 ℂ, tsupport φ ⊆ K →
      testSup (testD (l.map axis) (test hm φ)) ≤ B * testSize l.length φ := by
  induction l using List.reverseRecOn generalizing m with
  | nil =>
    obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hm.continuous.continuousOn
    refine ⟨max A 0, le_max_right _ _, fun φ hφ => ?_⟩
    rw [List.map_nil, testD_nil]
    refine ciSup_le fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · rw [test_apply, norm_mul, Complex.norm_real]
      exact mul_le_mul ((hA x (hφ hx)).trans (le_max_left _ _))
        ((le_testSup φ x).trans (testSup_le φ _)) (norm_nonneg _) (le_max_right _ _)
    rw [test_apply,image_eq_zero_of_notMem_tsupport hx,mul_zero,norm_zero]
    exact mul_nonneg (le_max_right _ _) (testSize_nonneg _ _)
  | append_singleton l i ih =>
    have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ m x (axis i)) :=
      (hm.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis i))
    obtain ⟨A,hA,h₁⟩ := ih hm
    obtain ⟨B,hB,h₂⟩ := ih hd
    refine ⟨A * count l.length + B, add_nonneg (mul_nonneg hA (count_nonneg _)) hB,
      fun φ hφ => ?_⟩
    rw [List.map_append, List.map_singleton, testD_append, test_derivative hm,
      List.length_append, List.length_singleton, add_mul, mul_assoc]
    have hadd (u v : Test 2 ℂ) : testD (l.map axis) (u+v) =
        testD (l.map axis) u + testD (l.map axis) v := by
      induction (l.map axis) with
      | nil => rfl
      | cons x xs ih =>
        simp only [testD, ih, TestFunction.lineDerivOp_eq_lineDerivCLM ℂ, map_add]
    rw [hadd]
    refine ciSup_le fun x => ?_
    rw [FunLike.coe_add,Pi.add_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (le_testSup _ _).trans ((h₁ _ ((testD_support _ _).trans hφ)).trans
        (mul_le_mul_of_nonneg_left (test_axis_bound i _ _) hA))
    exact (le_testSup _ _).trans ((h₂ φ hφ).trans
      (mul_le_mul_of_nonneg_left (testSize_mono (Nat.le_succ _) _) hB))

theorem test_product_bound (K : Set X) (hK : IsCompact K) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : Test 2 ℂ, tsupport φ ⊆ K →
      testSize k (test hm φ) ≤ B * testSize k φ := by
  choose B hB hb using test_word_product hm K hK
  refine ⟨∑ α ∈ indices 2 k, B (word α), Finset.sum_nonneg fun _ _ => hB _, fun φ hφ => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α hα => ?_
  have h := hb (word α) φ hφ
  rw [word_map, word_length] at h
  exact h.trans (mul_le_mul_of_nonneg_left (testSize_mono (mem_indices.mp hα) φ) (hB _))

end Curvature.Optical.Massive.Hessian
