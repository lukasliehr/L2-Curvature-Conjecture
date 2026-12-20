import Curvature.Harmonic.Subsamples
import Curvature.Harmonic.Margin

/-!
# Distances between labelled sample charts

For `st:fd019-2:distances` and `st:fd019-2:realize` the pair function is
zero before both charts are available. Restrict the target of each
sample chart to the given buffer before applying the lower bound.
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

variable (S : Samples hg p r₀ ε A)

/-- Actual distances on the common tail. -/
def pair (a b : A) (j : ℕ) (yz : X × X) : ℝ :=
  if h : S.labels.start a ≤ j ∧ S.labels.start b ≤ j then
    (hg j).dist ((S.chart a j h.1).symm yz.1) ((S.chart b j h.2).symm yz.2)
  else 0

theorem pair_eq {a b : A} {j : ℕ} (ha : S.labels.start a ≤ j) (hb : S.labels.start b ≤ j)
    (y z : X) :
    S.pair a b j (y,z) = (hg j).dist ((S.chart a j ha).symm y) ((S.chart b j hb).symm z) :=
  dif_pos ⟨ha,hb⟩

theorem subsequence_pair {i : ℕ → ℕ} (hi : StrictMono i) (a b : A) :
    (S.subsequence hi).pair a b = S.pair a b ∘ i := by
  funext j yz
  by_cases h : S.labels.start a ≤ i j ∧ S.labels.start b ≤ i j
  · have ha := (S.labels.start_subsequence_le_iff hi).mpr h.1
    have hb := (S.labels.start_subsequence_le_iff hi).mpr h.2
    exact ((S.subsequence hi).pair_eq ha hb yz.1 yz.2).trans
      (S.pair_eq h.1 h.2 yz.1 yz.2).symm
  · have h' : ¬((S.subsequence hi).labels.start a ≤ j ∧
        (S.subsequence hi).labels.start b ≤ j) := by
      simpa only [subsequence_labels, Labels.start_subsequence_le_iff] using h
    simp only [Function.comp_apply, pair, dif_neg h', dif_neg h]

include S in
omit [∀ j, ConnectedSpace (M j)] in
theorem two_subset_four :
    Metric.closedBall (0 : X) (2 * (r₀/10)) ⊆ ball 0 (4 * (r₀/10)) :=
  closedBall_subset_ball (by linarith [S.positive])

variable [∀ j, T2Space (M j)]

theorem symm_zero (a : A) (j : ℕ) (h : S.labels.start a ≤ j) :
    (S.chart a j h).symm 0 = S.point a j h := by
  have hx : S.point a j h ∈ (S.chart a j h).source := by
    rw [(S.harmonic a j h).source, (hg j).spatialBall_connected]
    letI := (hg j).metric
    change dist (S.point a j h) (S.point a j h) < r₀ / 2
    rw [dist_self]
    exact half_pos S.positive
  rw [← (S.harmonic a j h).centered]
  exact (S.chart a j h).left_inv hx

variable (a : A) (j : ℕ) (h : S.labels.start a ≤ j)

section
omit [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)]

private def restricted :=
  ((S.chart a j h).symm.restrOpen (ball 0 (4 * (r₀/10))) isOpen_ball).symm

private theorem restricted_atlas :
    S.restricted a j h ∈ maximalAtlas I ∞ (M j) := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  have ha := (S.harmonic a j h).atlas
  exact ⟨(contMDiffOn_of_mem_maximalAtlas ha).mono (fun _ hx => hx.1),
    (contMDiffOn_symm_of_mem_maximalAtlas ha).mono (fun _ hx => hx.1)⟩

private theorem restricted_comparison :
    Comparison (g j) (S.restricted a j h) (Real.exp ε) :=
  fun y hy => (S.harmonic a j h).exp_comparison y hy.1

private theorem restricted_target :
    (S.restricted a j h).target = ball 0 (4 * (r₀/10)) :=
  inter_eq_right.mpr (S.buffer a j h)

end

omit [∀ j, ConnectedSpace (M j)] in
theorem margin {y : X} (hy : y ∈ ball 0 (4 * (r₀/10))) {σ : ℝ}
    (hσ : σ ≤ 4 * (r₀/10) - ‖y‖) :
    (hg j).spatialBall ((S.chart a j h).symm y) (σ / Real.sqrt (Real.exp ε)) ⊆
      (S.chart a j h).symm '' ball y σ :=
  buffer_ball (hg j) (S.restricted_atlas a j h) (Real.exp_pos ε)
    (S.restricted_comparison a j h) (S.restricted_target a j h) hy hσ

theorem bilip {y z : X} (hy : y ∈ ball 0 (2 * (r₀/10))) (hz : z ∈ ball 0 (2 * (r₀/10))) :
    dist y z / (2 * Real.sqrt (Real.exp ε)) ≤
      (hg j).dist ((S.chart a j h).symm y) ((S.chart a j h).symm z) ∧
    (hg j).dist ((S.chart a j h).symm y) ((S.chart a j h).symm z) ≤
      Real.sqrt (Real.exp ε) * dist y z := by
  have he : 4 * (r₀/10) / 2 = 2 * (r₀/10) := by ring
  obtain ⟨hl,hu⟩ := chart_buffer (x := y) (y := z) (hg j) (S.restricted_atlas a j h)
    (Real.exp_pos ε) (S.restricted_comparison a j h) (S.restricted_target a j h)
    (by rwa [he]) (by rwa [he])
  rw [dist_eq_norm]
  constructor
  · rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ (hg j).dist _ _ from ENNReal.toReal_nonneg),
      (hg j).ofReal_dist]
    exact hl
  · rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), (hg j).ofReal_dist]
    exact hu

theorem upper {y z : X} (hy : y ∈ ball 0 (4 * (r₀/10))) (hz : z ∈ ball 0 (4 * (r₀/10))) :
    (hg j).dist ((S.chart a j h).symm y) ((S.chart a j h).symm z) ≤
      Real.sqrt (Real.exp ε) * dist y z := by
  let χ := S.chart a j h
  have hy' := S.buffer a j h hy
  have hz' := S.buffer a j h hz
  have hb := upper_distance (hg j) (S.harmonic a j h).atlas (Real.exp_pos ε)
    (S.harmonic a j h).exp_comparison (S.buffer a j h) (χ.map_target hy') (χ.map_target hz')
    (by rwa [χ.right_inv hy']) (by rwa [χ.right_inv hz'])
  rw [χ.right_inv hz', χ.right_inv hy', norm_sub_rev] at hb
  rw [dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff (by positivity), (hg j).ofReal_dist]
  exact hb

end Samples
end Curvature.Harmonic
