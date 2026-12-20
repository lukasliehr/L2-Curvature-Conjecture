import Curvature.Harmonic.Margin

/-!
# Sharp local comparison inside a coordinate ball

For `st:fd019-2:chart-lengths`, work in the inner quarter of the
flattened chart. The buffer radius can then be the whole coordinate
distance between the two endpoints, avoiding any fixed multiplicative loss.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.Flatten

local notation "I" => 𝓘(ℝ, X)

theorem quarter_distance {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold I ∞ M] [T2Space M] [PreconnectedSpace M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {χ : OpenPartialHomeomorph M X}
    {Q r : ℝ} (hχ : χ ∈ maximalAtlas I ∞ M) (hq : 0 < Q) (hc : Comparison g χ Q)
    (ht : χ.target = ball 0 r) {x y : X}
    (hx : x ∈ ball 0 (r/4)) (hy : y ∈ ball 0 (r/4)) :
    dist x y / Real.sqrt Q ≤ hg.dist (χ.symm x) (χ.symm y) ∧
    hg.dist (χ.symm x) (χ.symm y) ≤ Real.sqrt Q * dist x y := by
  rw [mem_ball,dist_zero_right] at hx hy
  have hx' : x ∈ χ.target := by rw [ht,mem_ball,dist_zero_right]; linarith [norm_nonneg x]
  have hy' : y ∈ χ.target := by rw [ht,mem_ball,dist_zero_right]; linarith [norm_nonneg y]
  constructor
  · by_contra! h
    have hs : dist x y ≤ r - ‖x‖ := by
      rw [dist_eq_norm]
      linarith [norm_sub_le x y, norm_nonneg x]
    have hm : χ.symm y ∈ hg.spatialBall (χ.symm x) (dist x y / Real.sqrt Q) := by
      rw [hg.spatialBall_connected]
      exact h
    obtain ⟨z,hz,he⟩ := buffer_ball hg hχ hq hc ht (show x ∈ ball 0 r from ht ▸ hx') hs hm
    have hz' : z ∈ χ.target := by
      rw [ht]
      exact ball_subset_ball' (show dist x y + dist x 0 ≤ r by rw [dist_zero_right]; linarith) hz
    have he' : z = y := χ.symm.injOn hz' hy' he
    rw [he', mem_ball, dist_comm] at hz
    exact (lt_irrefl _ hz)
  · have hh := upper_distance hg hχ hq hc (show ball 0 r ⊆ χ.target by rw [ht])
      (χ.map_target hx') (χ.map_target hy') (by rw [χ.right_inv hx',← ht]; exact hx')
      (by rw [χ.right_inv hy',← ht]; exact hy')
    rw [χ.right_inv hx', χ.right_inv hy', norm_sub_rev] at hh
    rw [dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff (by positivity), hg.ofReal_dist]
    exact hh

/-- After taking the limit in the chart index, remove the arbitrary
positive tolerance in the coefficient comparison. -/
theorem exact_of_comparison {D L Q : ℝ}
    (h : ∀ δ : ℝ, 0 < δ →
      D / Real.sqrt (1 + Q * δ) ≤ L ∧ L ≤ Real.sqrt (1 + Q * δ) * D) :
    L = D := by
  have ht : Tendsto (fun δ : ℝ => Real.sqrt (1 + Q * δ)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun δ : ℝ => Real.sqrt (1 + Q * δ)) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (hc.tendsto 0)
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      D / Real.sqrt (1 + Q * δ) ≤ L ∧ L ≤ Real.sqrt (1 + Q * δ) * D :=
    by filter_upwards [self_mem_nhdsWithin] with δ hδ using h δ hδ
  have h₁ := le_of_tendsto ((tendsto_const_nhds (x := D)).div ht one_ne_zero)
    (he.mono fun _ hh => hh.1)
  have h₂ := ge_of_tendsto (ht.mul_const D) (he.mono fun _ hh => hh.2)
  exact le_antisymm (h₂.trans_eq (one_mul D)) ((div_one D).symm.trans_le h₁)

end Curvature.Harmonic.Flatten
