import Curvature.Extension.Classical.Interior.Holder.Projection

/-!
# Uniform smallness through smooth composition

Positive-order derivatives retain at least one factor of the small
parameter in each chain-rule term. The order-zero value is estimated
on the segment from zero by the first derivative of the outer function.
-/

noncomputable section

open Filter Set Metric
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Classical.Interior.Holder

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : CorrectionValue → V} {B : ℝ} {m : ℕ}

private theorem outer_bounds (m : ℕ)
    (hF : ∀ z ∈ ellipticValues B, ContDiffAt ℝ ∞ F z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ ellipticValues B, ∀ n ≤ m+1, ‖iteratedFDeriv ℝ n F z‖ ≤ D := by
  have hc (n : ℕ) : ContinuousOn (iteratedFDeriv ℝ n F) (ellipticValues B) :=
    fun z hz ↦ ((hF z hz).continuousAt_iteratedFDeriv
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)).continuousWithinAt
  choose D hD using fun n ↦ (elliptic_compact B).exists_bound_of_continuousOn
    (E := CorrectionValue [×n]→L[ℝ] V) (f := iteratedFDeriv ℝ n F) (hc n)
  refine ⟨∑ i ∈ Finset.range (m+2), |D i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  intro z hz n hn
  exact ((hD n z hz).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun i ↦ |D i|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega : n < m+2)))

private theorem small_chain {v : X → CorrectionValue} {x : X} {D E : ℝ} {n : ℕ}
    (hn : 0 < n) (hv : ContDiffAt ℝ ∞ v x) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : E ∈ Icc (0:ℝ) 1)
    (hf : ContDiffAt ℝ ∞ F (v x))
    (hf' : ∀ i ≤ n, ‖iteratedFDeriv ℝ i F (v x)‖ ≤ D)
    (h : ∀ i ≤ n, ‖iteratedFDeriv ℝ i v x‖ ≤ B * E) :
    ‖iteratedFDeriv ℝ n (F ∘ v) x‖ ≤ (∑ π : OrderedFinpartition n, D * B ^ π.length) * E := by
  have hs := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  apply (Calculus.chain_bound (hf.of_le hs) (hv.of_le hs) (A := fun _ ↦ D)
    (B := fun _ ↦ B * E) hf' (fun i _ hi ↦ h i hi)).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun π _ ↦ ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← mul_assoc]
  have hpow : E ^ π.length ≤ E := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (π.length_pos hn)
    rw [hk,pow_add,pow_one]
    exact mul_le_of_le_one_right hE.1 (pow_le_one₀ hE.1 hE.2)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem composition_bound (m : ℕ) (hB : 1 ≤ B)
    (hF : ∀ z ∈ ellipticValues B, ContDiffAt ℝ ∞ F z) (h₀ : F 0 = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {v : X → CorrectionValue} {x : X} {E : ℝ},
      ContDiffAt ℝ ∞ v x → v x ∈ ellipticValues B → E ∈ Icc (0:ℝ) 1 →
      (∀ i ≤ m+1, ‖iteratedFDeriv ℝ i v x‖ ≤ B * E) →
      ∀ n ≤ m+1, ‖iteratedFDeriv ℝ n (F ∘ v) x‖ ≤ L * E := by
  obtain ⟨D,hD,hd⟩ := outer_bounds m hF
  let C := fun n ↦ ∑ π : OrderedFinpartition n, D * B ^ π.length
  have hB' := zero_le_one.trans hB
  have hc (n) : 0 ≤ C n := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hs : 0 ≤ ∑ i ∈ Finset.range (m+2), C i := Finset.sum_nonneg fun _ _ ↦ hc _
  refine ⟨D * B + ∑ i ∈ Finset.range (m+2), C i, add_nonneg (by positivity) hs, ?_⟩
  intro v x E hv hx hE h n hn
  rcases Nat.eq_zero_or_pos n with rfl|hn'
  · have h₁ (z : CorrectionValue) (hz : z ∈ ellipticValues B) :
        ‖fderiv ℝ F z‖ ≤ D := by
      simpa only [norm_iteratedFDeriv_one] using hd z hz 1 (by omega)
    have h₂ := (elliptic_convex B).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hF z hz).differentiableAt (by simp)) h₁ (elliptic_zero hB') hx
    rw [h₀, sub_zero, sub_zero] at h₂
    have h₃ := h 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at h₃ ⊢
    rw [Function.comp_apply]
    apply (h₂.trans (mul_le_mul_of_nonneg_left h₃ hD)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hs) hE.1
  · apply (small_chain hn' hv hB' hD hE (hF _ hx)
      (fun i hi ↦ hd _ hx i (hi.trans hn)) (fun i hi ↦ h i (hi.trans hn))).trans
    apply mul_le_mul_of_nonneg_right _ hE.1
    exact (Finset.single_le_sum (f := C) (fun _ _ ↦ hc _)
      (Finset.mem_range.mpr (by omega : n < m+2))).trans
        (le_add_of_nonneg_left (mul_nonneg hD hB'))

end Curvature.Extension.Classical.Interior.Holder
