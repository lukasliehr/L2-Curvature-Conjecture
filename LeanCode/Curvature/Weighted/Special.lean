import Curvature.Weighted.Spaces

/-!
# Low-order weighted Sobolev norms

The three specializations of Definition 5.8, part01.tex lines 7744–7751.
Sums over the degree layers retain one term per multi-index.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem weightedPartial_eq (Ω : Region) (f : X → E) {δ u : ℝ} {α : Index}
    (h : exponent δ α = u) :
    weightedPartial Ω δ α f = fun x => weight x ^ u • derivative Ω α f x := by
  funext x
  rw [weightedPartial, factor, h]

theorem norm_order_zero (Ω : Region) (f : X → E) :
    weightedNorm Ω 0 (-5 / 2) f = eLpNorm (fun x => weight x • f x) 2 (vol Ω) := by
  rw [weightedNorm_zero]
  simp [factor, show exponent (-5 / 2) 0 = 1 by norm_num [exponent]]

theorem norm_order_one (Ω : Region) (f : X → E) :
    normSq Ω 1 (-3 / 2) f = eLpNorm f 2 (vol Ω) ^ 2 +
      ∑ α : JetIndex 1 with degree α.val = 1,
        eLpNorm (fun x => weight x • derivative Ω α.val f x) 2 (vol Ω) ^ 2 := by
  rw [normSq, Finset.sum_filter, ← Fintype.sum_ite_eq (zeroIndex 1)
    (fun _ => eLpNorm f 2 (vol Ω) ^ 2), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases h : zeroIndex 1 = α
  · subst α
    simp [weightedPartial_eq Ω f (show exponent (-3 / 2) 0 = 0 by norm_num [exponent])]
  · have h₀ : degree α.val ≠ 0 := fun h' => h (Subtype.ext (degree_eq_zero.mp h').symm)
    have h₁ : degree α.val = 1 := by have := mem_indices.mp α.property; omega
    have he : exponent (-3 / 2) α.val = 1 := by norm_num [exponent, h₁]
    simp [h, h₁, weightedPartial_eq Ω f he]

theorem norm_order_two (Ω : Region) (f : X → E) :
    normSq Ω 2 (-1 / 2) f =
      eLpNorm (fun x => (weight x)⁻¹ • f x) 2 (vol Ω) ^ 2 +
      (∑ α : JetIndex 2 with degree α.val = 1, eLpNorm (derivative Ω α.val f) 2 (vol Ω) ^ 2) +
      ∑ α : JetIndex 2 with degree α.val = 2,
        eLpNorm (fun x => weight x • derivative Ω α.val f x) 2 (vol Ω) ^ 2 := by
  rw [normSq, Finset.sum_filter, Finset.sum_filter, ← Fintype.sum_ite_eq (zeroIndex 2)
    (fun _ => eLpNorm (fun x => (weight x)⁻¹ • f x) 2 (vol Ω) ^ 2),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases h : zeroIndex 2 = α
  · subst α
    have he : exponent (-1 / 2) 0 = -1 := by norm_num [exponent]
    simp [weightedPartial_eq Ω f he, Real.rpow_neg_one]
  · have h₀ : degree α.val ≠ 0 := fun h' => h (Subtype.ext (degree_eq_zero.mp h').symm)
    have h₁ : degree α.val = 1 ∨ degree α.val = 2 := by
      have := mem_indices.mp α.property
      omega
    rcases h₁ with ha | ha
    · have he : exponent (-1 / 2) α.val = 0 := by norm_num [exponent, ha]
      simp [h, ha, weightedPartial_eq Ω f he]
    · have he : exponent (-1 / 2) α.val = 1 := by norm_num [exponent, ha]
      simp [h, ha, weightedPartial_eq Ω f he]

end Curvature.Weighted
