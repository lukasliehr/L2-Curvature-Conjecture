import Curvature.Harmonic.Realization.Error
import Curvature.Harmonic.Diagonal
import Curvature.Harmonic.LimitBackground

/-!
# Compactness for all pairs of sampled charts

`st:fd019-2:realize`. Each label belongs to its first finite level
at every index where the chart exists. Thus a single pair-dependent
bound holds at every index, including those with zero pair function.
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

/-- A bound for the full sequence, using the levels where the two labels
first appear. -/
theorem pair_bound (a b : A) (j : ℕ) {y z : X}
    (hy : y ∈ ball 0 (4 * (r₀/10))) (hz : z ∈ ball 0 (4 * (r₀/10))) :
    S.pair a b j (y,z) ≤ (S.labels.firstLevel a : ℝ) + S.labels.firstLevel b + 2 + r₀ := by
  by_cases h : S.labels.start a ≤ j ∧ S.labels.start b ≤ j
  · have hd (d : A) (hh : S.labels.start d ≤ j) (v : X) (hv : v ∈ ball 0 (4 * (r₀/10))) :
        (hg j).dist (p j) ((S.chart d j hh).symm v) < (S.labels.firstLevel d : ℝ) + 1 + r₀/2 := by
      have ht := S.source_subset d j hh le_rfl ((S.chart d j hh).map_target (S.buffer d j hh hv))
      rw [(hg j).spatialBall_connected] at ht
      exact ht
    letI := (hg j).metric
    rw [S.pair_eq h.1 h.2, ← (hg j).metric_dist]
    refine (dist_triangle_left _ _ (p j)).trans ?_
    rw [(hg j).metric_dist, (hg j).metric_dist]
    linarith [hd a h.1 y hy,hd b h.2 z hz]
  · rw [pair, dif_neg h]
    have := S.positive
    positivity

private theorem pair_extract (a b : A) (i : ℕ → ℕ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ v : X × X → ℝ,
      TendstoUniformlyOn (S.pair a b ∘ (i ∘ k)) v atTop
        (ball 0 (2 * (r₀/10)) ×ˢ ball 0 (2 * (r₀/10))) := by
  classical
  let D := Metric.closedBall (0:X) (2 * (r₀/10))
  let K := D ×ˢ D
  letI : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let f := fun n => K.restrict (S.pair a b (i n))
  let M := (S.labels.firstLevel a : ℝ) + S.labels.firstLevel b + 2 + r₀
  let L := 2 * Real.sqrt (Real.exp ε)
  have hL : 0 < L := by unfold L; positivity
  have hb (n) (x : K) : f n x ∈ Metric.closedBall 0 M := by
    have h₀ : 0 ≤ f n x := S.pair_nonneg a b (i n) x.val
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg h₀]
    exact S.pair_bound a b (i n) (S.two_subset_four x.property.1) (S.two_subset_four x.property.2)
  have hl (n : ℕ) (x y : K) : dist (f n x) (f n y) ≤ L * dist x y :=
    S.pair_lipschitz a b (i n) (u := x.val) (v := y.val)
      ⟨S.two_subset_four x.property.1, S.two_subset_four x.property.2⟩
      ⟨S.two_subset_four y.property.1, S.two_subset_four y.property.2⟩
  have hc (n) : Continuous (f n) := by
    refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun δ hδ => ?_
    exact ⟨δ/L,div_pos hδ hL,fun y hy => (hl n y x).trans_lt ((lt_div_iff₀' hL).mp hy)⟩
  obtain ⟨k,hk,v,-,hv⟩ := LimitBackground.uniform_subsequence hc hb (fun x δ hδ =>
    ⟨δ/L,div_pos hδ hL,fun y hy n => (hl n x y).trans_lt ((lt_div_iff₀' hL).mp hy)⟩)
  let u := fun x => if hx : x ∈ K then v ⟨x,hx⟩ else 0
  have hu : K.restrict u = v := by
    funext x
    simp [u, Set.restrict, x.property]
  have ht : TendstoUniformlyOn (S.pair a b ∘ (i ∘ k)) u atTop K := by
    rw [tendstoUniformlyOn_iff_restrict, hu]
    exact hv
  exact ⟨k,hk,u,ht.mono (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)⟩

theorem pair_limits :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ d : A → A → X × X → ℝ, ∀ a b,
      TendstoUniformlyOn (S.pair a b ∘ i) (d a b) atTop
        (ball 0 (2 * (r₀/10)) ×ˢ ball 0 (2 * (r₀/10))) := by
  letI := S.labels.countable
  let P := fun (ab : A × A) (i : ℕ → ℕ) => ∃ v : X × X → ℝ,
    TendstoUniformlyOn (S.pair ab.1 ab.2 ∘ i) v atTop
      (ball 0 (2 * (r₀/10)) ×ˢ ball 0 (2 * (r₀/10)))
  have he (ab : A × A) (i) (_ : StrictMono i) :
      ∃ k : ℕ → ℕ, StrictMono k ∧ P ab (i ∘ k) :=
    S.pair_extract ab.1 ab.2 i
  have hs (ab) (i) (_ : StrictMono i) (h : P ab i) (k : ℕ → ℕ) (hk : StrictMono k) :
      P ab (i ∘ k) := by
    obtain ⟨v,hv⟩ := h
    exact ⟨v,hv.seq_tendstoUniformlyOn k hk.tendsto_atTop⟩
  have ht (ab) (i) (_ : StrictMono i) (n : ℕ) (h : P ab (fun j => i (n + j))) :
      P ab i := by
    obtain ⟨v,hv⟩ := h
    refine ⟨v, Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_⟩
    rw [← map_add_atTop_eq_nat n, eventually_map]
    simpa only [Function.comp_apply,Nat.add_comm n] using Metric.tendstoUniformlyOn_iff.mp hv δ hδ
  obtain ⟨i,hi,h⟩ := diagonal P he hs ht
  choose d hd using h
  exact ⟨i,hi,fun a b => d (a,b),fun a b => hd (a,b)⟩

end Samples
end Curvature.Harmonic
