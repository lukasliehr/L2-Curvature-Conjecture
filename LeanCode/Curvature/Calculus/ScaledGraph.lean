import Curvature.Calculus.ScaledChain

/-!
# Composition with a graph that vanishes at zero seed

For `st:classical-extension:smooth`, subtract the composition with the
zero seed at the level of multilinear maps. Thus even a derivative purely
in the translation variables retains a factor of the low norm.
-/

open Filter Metric Set Finset Curvature.Hilbert.ImplicitBall
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Calculus

variable {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j n : ℕ} {u : E → P} {f : Domain E P → F} {τ δ C r : ℝ} {A : ℕ → ℝ}

private theorem horizontal_bound (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (horizontal E P) 0‖ ≤ 1 := by
  cases j with
  | zero => omega
  | succ m =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (horizontal E P) =
      fun _ => horizontal E P by funext x; exact (horizontal E P).hasFDerivAt.fderiv]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [norm_iteratedFDeriv_zero]
      exact horizontal_le
    · rw [iteratedFDeriv_const_of_ne hm.ne', Pi.zero_apply, norm_zero]
      exact zero_le_one

private theorem graph_sub_bound (hu : ContDiffAt ℝ j u 0) :
    ‖iteratedFDeriv ℝ j (graph u) 0 - iteratedFDeriv ℝ j (horizontal E P) 0‖ ≤
      ‖iteratedFDeriv ℝ j u 0‖ := by
  rw [graph_derivative hu, add_sub_cancel_left]
  exact ((vertical E P).norm_compContinuousMultilinearMap_le _).trans
    (mul_le_of_le_one_left (norm_nonneg _) vertical_le)

def comparison (A : ℕ → ℝ) (C : ℝ) (n : ℕ) :=
  ∑ π : OrderedFinpartition n,
    (A π.length * π.length * (1 + C) ^ (π.length - 1) * C + A (π.length+1) * C)

theorem scaled_graph (hf : ContDiffOn ℝ ∞ f (ball 0 τ))
    (hf₀ : ∀ t, pair t (0 : P) ∈ ball 0 τ → f (pair t 0) = 0)
    (hA : ∀ i : ℕ, ∀ x ∈ ball (0 : Domain E P) τ, ‖iteratedFDeriv ℝ i f x‖ ≤ A i)
    (hu : ContDiffAt ℝ n u 0) (hm : graph u 0 ∈ ball 0 τ) (hτ : 0 < τ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : 0 ≤ C) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hn : 1 ≤ n)
    (hbound : ∀ i ≤ n, r ^ i * ‖iteratedFDeriv ℝ i u 0‖ ≤ C * δ) :
    r ^ n * ‖iteratedFDeriv ℝ n (f ∘ graph u) 0‖ ≤ comparison A C n * δ := by
  let L := horizontal E P
  have hl : L 0 ∈ ball 0 τ := by rw [map_zero]; exact mem_ball_self hτ
  have he : f ∘ L =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [L.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hl)]
      with t ht using hf₀ t ht
  have hz : iteratedFDeriv ℝ n (f ∘ L) 0 = 0 := by
    rw [(he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds, iteratedFDeriv_const_of_ne (by omega : n ≠ 0)]
    rfl
  have hf' := hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  have he₀ := hbound 0 (Nat.zero_le _)
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at he₀
  have hd : ‖graph u 0 - L 0‖ ≤ C * δ := by
    rw [map_zero, sub_zero, graph, pair_norm, norm_zero, zero_add]
    exact he₀
  rw [← sub_zero (iteratedFDeriv ℝ n (f ∘ graph u) 0), ← hz,
    chain_sum (hf'.contDiffAt (isOpen_ball.mem_nhds hm)) (graph_smooth hu),
    chain_sum (hf'.contDiffAt (isOpen_ball.mem_nhds hl)) L.contDiff.contDiffAt,
    ← sum_sub_distrib, comparison, sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hr n)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun π _ => ?_
  have hd' := outer_variation isOpen_ball (convex_ball _ _) hf hA hm hl π.length
  have hpos := (norm_nonneg _).trans (hA (π.length+1) _ hm)
  refine scaled_difference π hc hδ hδ' hr (hA π.length _ hm)
    (hd'.trans (mul_le_mul_of_nonneg_left hd hpos)) ?_ ?_
  · intro i
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr hr')).trans
      (horizontal_bound (π.partSize_pos i))
  · intro i
    exact (mul_le_mul_of_nonneg_left
      (graph_sub_bound (hu.of_le (by exact_mod_cast π.partSize_le i)))
      (pow_nonneg hr _)).trans (hbound _ (π.partSize_le i))

end Curvature.Calculus
