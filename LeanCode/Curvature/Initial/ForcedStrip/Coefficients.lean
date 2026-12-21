import Curvature.Alignment.Background
import Curvature.Calculus.Segment
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform coefficient bounds on compact sets

Lemma 49.42, `st:fm062-4:coefficient-bounds`. The bound is chosen
before both endpoints. Convexity is required only of the segment,
so the compact set itself may be nonconvex or empty.
-/

open Filter Set
open scoped ContDiff

namespace Curvature.Initial.ForcedStrip

theorem coefficient_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O K : Set E} {f : E → F} (ho : IsOpen O) (hc : IsClosed K)
    (hb : Bornology.IsBounded K) (hs : K ⊆ O) (hf : ContDiffOn ℝ ∞ f O) (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ (K = ∅ → M = 1) ∧
      (∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ M) ∧
      ∀ j < m, ∀ x y, segment ℝ x y ⊆ K →
        ‖iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j f x‖ ≤ M * ‖y-x‖ := by
  have hk := Metric.isCompact_of_isClosed_isBounded hc hb
  choose B hB hE h using Alignment.derivative_bound ho hf hk hs
  let M := 1 + ∑ j ∈ Finset.range (m+1), B j
  have H (j : ℕ) (hj : j ≤ m) (x : E) (hx : x ∈ K) : ‖iteratedFDeriv ℝ j f x‖ ≤ M := by
    have hu := (hf.contDiffAt (ho.mem_nhds (hs hx))).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn hu (hs hx)]
    exact (h j x hx).trans ((Finset.single_le_sum (f := B) (fun i _ => hB i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨M,le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hB i),
    fun he => by simp [M,fun j => hE j he],H,?_⟩
  intro j hj x y hxy
  refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := iteratedFDeriv ℝ j f) (fun t ht => ?_) (fun t ht => ?_)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  · exact (hf.contDiffAt (ho.mem_nhds (hs (hxy ht)))).differentiableAt_iteratedFDeriv
      (by exact_mod_cast (WithTop.coe_lt_top (j : ℕ)))
  · rw [norm_fderiv_iteratedFDeriv]
    exact H (j+1) hj t (hxy ht)

end Curvature.Initial.ForcedStrip
