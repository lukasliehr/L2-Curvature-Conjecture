import Curvature.Analysis.AbsoluteSums
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The discrete Schur estimate

Part 2, `st:operator-a:discrete-schur`. Sums over arbitrary index sets are extended sums,
the suprema of the finite partial sums. A finite set of index pairs lies in the product of
its projections, where the finite Cauchy inequality applies.
-/

open scoped ENNReal
noncomputable section

namespace Curvature

variable {I J : Type*} {k : I → J → ℝ} {A B : ℝ} {s : I → ℝ} {t : J → ℝ}

private theorem partial_row {K : Type*} {f : K → ℝ} (hf : ∀ i, 0 ≤ f i) {A : ℝ} (hA : 0 ≤ A)
    (h : ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal A) (S : Finset K) : ∑ i ∈ S, f i ≤ A := by
  refine (ENNReal.ofReal_le_ofReal_iff hA).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hf i]
  exact (ENNReal.sum_le_tsum S).trans h

theorem finite_schur (hk : ∀ a b, 0 ≤ k a b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ a, ∑' b, ENNReal.ofReal (k a b) ≤ ENNReal.ofReal A)
    (h₂ : ∀ b, ∑' a, ENNReal.ofReal (k a b) ≤ ENNReal.ofReal B)
    (hs₀ : ∀ a, 0 ≤ s a) (ht₀ : ∀ b, 0 ≤ t b)
    (hs : Summable fun a => s a ^ 2) (ht : Summable fun b => t b ^ 2) (S : Finset (I × J)) :
    ∑ p ∈ S, k p.1 p.2 * s p.1 * t p.2 ≤
      √(A*B) * √(∑' a, s a ^ 2) * √(∑' b, t b ^ 2) := by
  classical
  have hsub : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hn (p : I × J) : 0 ≤ k p.1 p.2 * s p.1 * t p.2 :=
    mul_nonneg (mul_nonneg (hk ..) (hs₀ _)) (ht₀ _)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hn p).trans ?_
  have hc := Real.sum_sqrt_mul_sqrt_le (S.image Prod.fst ×ˢ S.image Prod.snd)
    (f := fun p => k p.1 p.2 * s p.1 ^ 2) (g := fun p => k p.1 p.2 * t p.2 ^ 2)
    (fun p => mul_nonneg (hk ..) (sq_nonneg _)) (fun p => mul_nonneg (hk ..) (sq_nonneg _))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) (hc.trans ?_)
  · rw [Real.sqrt_mul (hk ..), Real.sqrt_mul (hk ..), Real.sqrt_sq (hs₀ _), Real.sqrt_sq (ht₀ _),
      mul_mul_mul_comm, Real.mul_self_sqrt (hk ..), mul_assoc]
  have ha : ∑ p ∈ S.image Prod.fst ×ˢ S.image Prod.snd, k p.1 p.2 * s p.1 ^ 2 ≤
      A * ∑' a, s a ^ 2 := by
    rw [Finset.sum_product]
    simp only [← Finset.sum_mul]
    refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (partial_row (hk a) hA (h₁ a) _) (sq_nonneg (s a))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun _ _ => sq_nonneg _) hA
  have hb : ∑ p ∈ S.image Prod.fst ×ˢ S.image Prod.snd, k p.1 p.2 * t p.2 ^ 2 ≤
      B * ∑' b, t b ^ 2 := by
    rw [Finset.sum_product_right]
    simp only [← Finset.sum_mul]
    refine (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
      (partial_row (fun a => hk a b) hB (h₂ b) _) (sq_nonneg (t b))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ht.sum_le_tsum _ fun _ _ => sq_nonneg _) hB
  refine (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul hA, Real.sqrt_mul hB, Real.sqrt_mul hA]
  ring

/-- **Corollary `st:operator-a:discrete-schur`.** -/
theorem discrete_schur (hk : ∀ a b, 0 ≤ k a b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ a, ∑' b, ENNReal.ofReal (k a b) ≤ ENNReal.ofReal A)
    (h₂ : ∀ b, ∑' a, ENNReal.ofReal (k a b) ≤ ENNReal.ofReal B)
    (hs₀ : ∀ a, 0 ≤ s a) (ht₀ : ∀ b, 0 ≤ t b)
    (hs : Summable fun a => s a ^ 2) (ht : Summable fun b => t b ^ 2) :
    ∑' p : I × J, ENNReal.ofReal (k p.1 p.2 * s p.1 * t p.2) ≤
      ENNReal.ofReal (√(A*B) * √(∑' a, s a ^ 2) * √(∑' b, t b ^ 2)) ∧
    ∀ q : I → J → ℂ, (∀ a b, ‖q a b‖ ≤ k a b * s a * t b) →
      Summable (fun p : I × J => ‖q p.1 p.2‖) ∧ Summable (fun p : I × J => q p.1 p.2) ∧
      ‖∑' p : I × J, q p.1 p.2‖ ≤ √(A*B) * √(∑' a, s a ^ 2) * √(∑' b, t b ^ 2) := by
  have h := finite_schur hk hA hB h₁ h₂ hs₀ ht₀ hs ht
  refine ⟨?_, fun q hq => absolute_sums _ fun S =>
    (Finset.sum_le_sum fun p _ => hq p.1 p.2).trans (h S)⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ =>
    mul_nonneg (mul_nonneg (hk ..) (hs₀ _)) (ht₀ _)]
  exact ENNReal.ofReal_le_ofReal (h S)

end Curvature
