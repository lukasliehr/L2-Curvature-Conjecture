import Curvature.Harmonic.Realization.Basic

/-!
# Finite uniform errors for chart distances

For `st:fd019-2:distances` the real supremum is bounded by the sum of
the two distances between chart centres plus the four displacements
from the centres. The zero convention also bounds the initial terms.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

universe u v w
local notation "I" => 𝓘(ℝ, X)

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}

namespace Samples

variable [∀ j, T2Space (M j)] (S : Samples hg p r₀ ε A)

/-- A common Lipschitz bound in the maximum product metric, also
valid for arguments on the boundary of the smaller chart ball. -/
theorem pair_lipschitz (a b : A) (j : ℕ) {u v : X × X}
    (hu : u ∈ ball 0 (4 * (r₀/10)) ×ˢ ball 0 (4 * (r₀/10)))
    (hv : v ∈ ball 0 (4 * (r₀/10)) ×ˢ ball 0 (4 * (r₀/10))) :
    dist (S.pair a b j u) (S.pair a b j v) ≤ 2 * Real.sqrt (Real.exp ε) * dist u v := by
  by_cases h : S.labels.start a ≤ j ∧ S.labels.start b ≤ j
  · letI := (hg j).metric
    rw [pair, pair, dif_pos h, dif_pos h, ← (hg j).metric_dist, ← (hg j).metric_dist]
    refine (dist_dist_dist_le _ _ _ _).trans ((add_le_add
      (S.upper a j h.1 hu.1 hv.1) (S.upper b j h.2 hu.2 hv.2)).trans ?_)
    rw [Prod.dist_eq, two_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _))
  · rw [pair, pair, dif_neg h, dif_neg h, dist_self]
    positivity

omit [∀ j, T2Space (M j)] in
theorem pair_nonneg (a b : A) (j : ℕ) (u : X × X) : 0 ≤ S.pair a b j u := by
  unfold pair
  split
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

end Samples

namespace Realization

variable {S : Samples hg p r₀ ε A} {Y : Type w} [MetricSpace Y] (R : Realization S Y)

/-- The supremum over the pair of open chart balls. -/
def error (a b : A) (j : ℕ) : ℝ :=
  ⨆ yz : (ball (0 : X) (2 * (r₀/10)) ×ˢ ball (0 : X) (2 * (r₀/10))),
    |S.pair a b j yz.val - dist (R.F a yz.val.1) (R.F b yz.val.2)|

@[simp] theorem subsequence_error {i : ℕ → ℕ} (hi : StrictMono i) (a b : A) (j : ℕ) :
    (R.subsequence hi).error a b j = R.error a b (i j) := by
  simp only [error, S.subsequence_pair hi, Function.comp_apply, subsequence_F]

section Isometry

variable {Z : Type*} [MetricSpace Z] (e : Y ≃ᵢ Z)

/-- Transport the realization to an isometric model of its limit space. -/
def transport : Realization S Z where
  F a := e ∘ R.F a
  bilip a y hy z hz := by
    simpa only [Function.comp_apply, e.dist_eq] using R.bilip a y hy z hz
  cover z := by
    obtain ⟨x,rfl⟩ := e.surjective z
    obtain ⟨a,y,hy,rfl⟩ := R.cover x
    exact ⟨a,y,hy,rfl⟩
  uniform a b := by
    simp only [Function.comp_apply, e.dist_eq]
    exact R.uniform a b

@[simp] theorem transport_F (a : A) (y : X) : (R.transport e).F a y = e (R.F a y) := rfl

@[simp] theorem transport_pX : (R.transport e).pX = e R.pX := rfl

@[simp] theorem transport_error (a b : A) (j : ℕ) : (R.transport e).error a b j = R.error a b j := by
  simp only [error, transport_F, e.dist_eq]

end Isometry

variable [∀ j, T2Space (M j)]

private theorem point_bound (a b : A) (j : ℕ) {y z : X}
    (hy : y ∈ ball 0 (2 * (r₀/10))) (hz : z ∈ ball 0 (2 * (r₀/10))) :
    |S.pair a b j (y,z) - dist (R.F a y) (R.F b z)| ≤
      S.pair a b j (0,0) + dist (R.F a 0) (R.F b 0) + 8 * (r₀/10) * Real.sqrt (Real.exp ε) := by
  have h₀ : (0 : X) ∈ ball 0 (2 * (r₀/10)) := mem_ball_self (by linarith [S.positive])
  have hi := ball_subset_closedBall.trans S.two_subset_four
  have hp := S.pair_lipschitz a b j (u := (y,z)) (v := (0,0)) ⟨hi hy,hi hz⟩ ⟨hi h₀,hi h₀⟩
  have hd : dist (y,z) ((0,0) : X × X) ≤ 2 * (r₀/10) := by
    rw [Prod.dist_eq]
    exact max_le (mem_ball.mp hy).le (mem_ball.mp hz).le
  have ht := (le_abs_self _).trans ((Real.dist_eq _ _).symm.trans_le (hp.trans
    (mul_le_mul_of_nonneg_left hd (by positivity))))
  have hq := Real.sqrt_nonneg (Real.exp ε)
  have hu := (dist_triangle4_right (R.F a y) (R.F b z) (R.F a 0) (R.F b 0)).trans
    (add_le_add (add_le_add
      ((R.bilip a y hy 0 h₀).2.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le hq))
      ((R.bilip b z hz 0 h₀).2.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hz).le hq))) le_rfl)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (S.pair_nonneg _ _ _ _), abs_of_nonneg dist_nonneg]
  linarith

theorem le_error (a b : A) (j : ℕ) {y z : X}
    (hy : y ∈ ball 0 (2 * (r₀/10))) (hz : z ∈ ball 0 (2 * (r₀/10))) :
    |S.pair a b j (y,z) - dist (R.F a y) (R.F b z)| ≤ R.error a b j := by
  unfold error
  refine le_ciSup (f := fun yz :
      (ball (0 : X) (2 * (r₀/10)) ×ˢ ball (0 : X) (2 * (r₀/10))) =>
      |S.pair a b j yz.val - dist (R.F a yz.val.1) (R.F b yz.val.2)|) ?_ ⟨(y,z),hy,hz⟩
  exact ⟨_, forall_mem_range.mpr fun yz => R.point_bound a b j yz.property.1 yz.property.2⟩

theorem error_bound (a b : A) (j : ℕ) : R.error a b j ≤
    S.pair a b j (0,0) + dist (R.F a 0) (R.F b 0) + 8 * (r₀/10) * Real.sqrt (Real.exp ε) := by
  have h₀ : (0 : X) ∈ ball 0 (2 * (r₀/10)) := mem_ball_self (by linarith [S.positive])
  letI : Nonempty ↥(ball (0 : X) (2 * (r₀/10)) ×ˢ ball (0 : X) (2 * (r₀/10))) :=
    ⟨⟨(0,0),h₀,h₀⟩⟩
  exact ciSup_le fun yz => R.point_bound a b j yz.property.1 yz.property.2

theorem error_nonneg (a b : A) (j : ℕ) : 0 ≤ R.error a b j := by
  have h₀ : (0 : X) ∈ ball 0 (2 * (r₀/10)) := mem_ball_self (by linarith [S.positive])
  exact (abs_nonneg _).trans (R.le_error a b j h₀ h₀)

theorem error_tendsto (a b : A) : Tendsto (R.error a b) atTop (𝓝 0) := by
  have h₀ : (0 : X) ∈ ball 0 (2 * (r₀/10)) := mem_ball_self (by linarith [S.positive])
  letI : Nonempty ↥(ball (0 : X) (2 * (r₀/10)) ×ˢ ball (0 : X) (2 * (r₀/10))) :=
    ⟨⟨(0,0),h₀,h₀⟩⟩
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (R.uniform a b) _ (half_pos hδ)] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (R.error_nonneg _ _ _)]
  refine lt_of_le_of_lt (ciSup_le fun yz => ?_) (half_lt_self hδ)
  rw [← Real.dist_eq, dist_comm]
  exact (hj yz.val yz.property).le

end Realization
end Curvature.Harmonic
