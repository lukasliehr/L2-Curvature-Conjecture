import Curvature.Hilbert.Implicit.Domain
import Curvature.Hilbert.Implicit.Constants

/-!
# Isolating the highest derivative of the implicit solution

Step 4 of Theorem 6.16 (`st:hilbert-a:implicit-ball`). All identities are
between continuous multilinear maps. The principal part has exactly the
vertical derivative as coefficient from the second order on.
-/

open Filter Finset Curvature.Calculus
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Hilbert.ImplicitBall

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Domain X Y → Z} {k : ℕ∞ω} {n : ℕ} {x : X} {s : X → Y}

def graph (s : X → Y) (t : X) := pair t (s t)

theorem graph_eq (s : X → Y) :
    graph s = (horizontal X Y : X → Domain X Y) + (vertical X Y ∘ s) := by
  funext t
  exact pair_eq _ _

theorem graph_smooth (hs : ContDiffAt ℝ k s x) : ContDiffAt ℝ k (graph s) x := by
  rw [graph_eq]
  exact (horizontal X Y).contDiff.contDiffAt.add ((vertical X Y).contDiff.contDiffAt.comp x hs)

theorem graph_derivative (hs : ContDiffAt ℝ n s x) : iteratedFDeriv ℝ n (graph s) x =
    iteratedFDeriv ℝ n (horizontal X Y) x +
      (vertical X Y).compContinuousMultilinearMap (iteratedFDeriv ℝ n s x) := by
  rw [graph_eq, iteratedFDeriv_add_apply (horizontal X Y).contDiff.contDiffAt
    ((vertical X Y).contDiff.contDiffAt.comp x hs),
    (vertical X Y).iteratedFDeriv_comp_left hs le_rfl]

theorem graph_higher (hn : 2 ≤ n) (hs : ContDiffAt ℝ n s x) :
    iteratedFDeriv ℝ n (graph s) x =
      (vertical X Y).compContinuousMultilinearMap (iteratedFDeriv ℝ n s x) := by
  rw [graph_derivative hs]
  suffices iteratedFDeriv ℝ n (horizontal X Y) x = 0 by rw [this, zero_add]
  cases n with
  | zero => omega
  | succ m =>
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, show fderiv ℝ (horizontal X Y) =
        fun _ => horizontal X Y by funext t; exact (horizontal X Y).hasFDerivAt.fderiv,
      iteratedFDeriv_const_of_ne (by omega : m ≠ 0)]
    exact norm_zero

theorem graph_norm (hn : 1 ≤ n) (hs : ContDiffAt ℝ n s x) {C : ℝ}
    (hb : ‖iteratedFDeriv ℝ n s x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (graph s) x‖ ≤ graphBound n C := by
  have hv := ((vertical X Y).norm_compContinuousMultilinearMap_le
    (iteratedFDeriv ℝ n s x)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) vertical_le).trans hb)
  by_cases h : n = 1
  · subst n
    rw [graph_derivative hs, graphBound, if_pos rfl]
    refine (norm_add_le _ _).trans (add_le_add ?_ hv)
    rw [norm_iteratedFDeriv_one, (horizontal X Y).hasFDerivAt.fderiv]
    exact horizontal_le
  rw [graph_higher (by omega) hs, graphBound, if_neg h]
  exact hv

theorem highest_term (hn : 2 ≤ n) (hs : ContDiffAt ℝ n s x)
    (hf : ContDiffAt ℝ n F (graph s x)) (hz : F ∘ graph s =ᶠ[𝓝 x] fun _ => 0) :
    (Dy F x (s x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n s x) =
      -(∑ π ∈ properPartitions n, chainTerm F (graph s) x π) := by
  have hc := chain_split (by omega : 0 < n) hf (graph_smooth hs)
  rw [(hz.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds,
    iteratedFDeriv_const_of_ne (by omega : n ≠ 0), Pi.zero_apply, graph_higher hn hs] at hc
  exact eq_neg_of_add_eq_zero_left hc.symm

theorem higher_bound (hn : 2 ≤ n) (hs : ContDiffAt ℝ n s x)
    (hf : ContDiffAt ℝ n F (graph s x)) (hz : F ∘ graph s =ᶠ[𝓝 x] fun _ => 0)
    {K : ℝ} {M : ℕ → ℝ} (hK : 0 ≤ K) (hi : (Dy F x (s x)).IsInvertible)
    (hi' : ‖(Dy F x (s x)).inverse‖ ≤ K)
    (hb : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i F (graph s x)‖ ≤ M i)
    (ih : ∀ j, 1 ≤ j → j < n → ‖iteratedFDeriv ℝ j s x‖ ≤ constant K M j) :
    ‖iteratedFDeriv ℝ n s x‖ ≤ constant K M n := by
  have he : iteratedFDeriv ℝ n s x =
      (Dy F x (s x)).inverse.compContinuousMultilinearMap
        ((Dy F x (s x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n s x)) := by
    ext v
    exact (hi.inverse_apply_eq.mpr rfl).symm
  rw [he, highest_term hn hs hf hz, constant_eq K M hn]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul hi' ?_ (norm_nonneg _) hK)
  rw [norm_neg]
  refine (norm_sum_le _ _).trans (sum_le_sum fun π hπ => (chainTerm_bound π).trans ?_)
  have hf' := hb π.length (π.length_pos (by omega)) π.length_le
  refine mul_le_mul hf' (prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_)
    (prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans hf')
  exact graph_norm (π.partSize_pos i) (hs.of_le (by exact_mod_cast π.partSize_le i))
    (ih _ (π.partSize_pos i) (partSize_lt hπ i))

end Curvature.Hilbert.ImplicitBall
