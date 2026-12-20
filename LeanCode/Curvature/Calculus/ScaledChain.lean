import Curvature.Extension.Selection

/-!
# Comparing chain rules at a common scale

The quantitative composition step of `st:classical-extension:smooth`.
A block with j directions carries the factor r^j. Their product in every
partition is r^n, so one multilinear difference estimate controls the
terms containing a seed derivative and the pure translation term together.
-/

open Filter Metric Set Finset
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Calculus

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ}

theorem scaled_partition (π : OrderedFinpartition n) (r : ℝ)
    (L : G [×π.length]→L[ℝ] F) (A : ∀ i, E [×π.partSize i]→L[ℝ] G) :
    π.compAlongOrderedFinpartition L (fun i => (r ^ π.partSize i) • A i) =
      (r ^ n) • π.compAlongOrderedFinpartition L A := by
  have he := (π.compAlongOrderedFinpartitionL ℝ E G F L).map_smul_univ
    (fun i => r ^ π.partSize i) A
  rw [prod_pow_eq_pow_sum, size_sum] at he
  exact he

theorem scaled_difference (π : OrderedFinpartition n) {C δ r A B : ℝ}
    (hc : 0 ≤ C) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hr : 0 ≤ r)
    {L L₀ : G [×π.length]→L[ℝ] F} {u u₀ : ∀ i, E [×π.partSize i]→L[ℝ] G}
    (hl : ‖L‖ ≤ A) (hl' : ‖L - L₀‖ ≤ B * (C * δ))
    (h₀ : ∀ i, r ^ π.partSize i * ‖u₀ i‖ ≤ 1)
    (hu : ∀ i, r ^ π.partSize i * ‖u i - u₀ i‖ ≤ C * δ) :
    r ^ n * ‖π.compAlongOrderedFinpartition L u - π.compAlongOrderedFinpartition L₀ u₀‖ ≤
      (A * π.length * (1 + C) ^ (π.length - 1) * C + B * C) * δ := by
  let v := fun i => r ^ π.partSize i • u i
  let v₀ := fun i => r ^ π.partSize i • u₀ i
  have hA := (norm_nonneg _).trans hl
  have hb (i) : ‖v₀ i‖ ≤ 1 := by
    rw [show v₀ i = _ from rfl, norm_smul, Real.norm_of_nonneg (pow_nonneg hr _)]
    exact h₀ i
  have hv : ‖v - v₀‖ ≤ C * δ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc hδ)).mpr fun i => ?_
    change ‖r ^ π.partSize i • u i - r ^ π.partSize i • u₀ i‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg hr _)]
    exact hu i
  have hh : ‖v₀‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hb
  have hm : max ‖v‖ ‖v₀‖ ≤ 1 + C := by
    have := norm_sub_norm_le v v₀
    exact max_le (by nlinarith) (by linarith)
  have hp : ∏ i, ‖v₀ i‖ ≤ 1 :=
    prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hb i)
  have hd := π.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le L L₀ v v₀
  have he : ‖π.compAlongOrderedFinpartition L v - π.compAlongOrderedFinpartition L₀ v₀‖ =
      r ^ n * ‖π.compAlongOrderedFinpartition L u - π.compAlongOrderedFinpartition L₀ u₀‖ := by
    dsimp only [v,v₀]
    rw [scaled_partition, scaled_partition, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hr _)]
  rw [← he]
  refine hd.trans ?_
  have h₁ : ‖L‖ * π.length * max ‖v‖ ‖v₀‖ ^ (π.length - 1) * ‖v - v₀‖ ≤
      A * π.length * (1 + C) ^ (π.length - 1) * (C * δ) := by
    gcongr
  have h₂ := (mul_le_of_le_one_right (norm_nonneg (L - L₀)) hp).trans hl'
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem outer_variation {f : E → F} {U : Set E} {x y : E} (ho : IsOpen U)
    (hc : Convex ℝ U) (hf : ContDiffOn ℝ ∞ f U)
    {A : ℕ → ℝ} (hb : ∀ i : ℕ, ∀ t ∈ U, ‖iteratedFDeriv ℝ i f t‖ ≤ A i)
    (hx : x ∈ U) (hy : y ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j f y‖ ≤ A (j+1) * ‖x - y‖ := by
  refine hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := iteratedFDeriv ℝ j f)
    (fun t ht => ?_) (fun t ht => ?_) hy hx
  · exact (hf.contDiffAt (ho.mem_nhds ht)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast (WithTop.coe_lt_top (j : ℕ)))
  · rw [norm_fderiv_iteratedFDeriv]
    exact hb _ _ ht

end Curvature.Calculus
