import Curvature.Harmonic.Flat.Basic
import Curvature.Harmonic.Realization.Basic
import Curvature.Harmonic.OpenCover.Prelimit

/-!
# Finite chains in the chart distance limit

For `st:fd019-2:identify`, condition (2), first transfer a strict split
of the length budget to the limit space. A single intermediate point
only uses two pair errors. Induction entirely within the limit gives
a chain of n links, each strictly shorter than R/n.
-/

open Filter Metric Set Manifold Finset
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

section Split
variable {Y : Type*} [MetricSpace Y]

private theorem split_segment (h : HasApproximateSegments Y) (x y : Y) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hd : dist x y < r + s) :
    ∃ z, dist x z < r ∧ dist z y < s := by
  obtain ⟨t,ht,htr⟩ := exists_between (max_lt hr (by linarith : dist x y - s < r))
  obtain ⟨ht₀,ht'⟩ := max_lt_iff.mp ht
  have hy : y ∈ Metric.closedBall x (dist x y) := mem_closedBall'.mpr le_rfl
  have hu := h.subset_thickening (x := x) ht₀.le hs (by linarith : dist x y < t + s)
  obtain ⟨z,hz,hzy⟩ := mem_thickening_iff.mp (hu hy)
  exact ⟨z,(mem_closedBall'.mp hz).trans_lt htr,by rwa [dist_comm]⟩

private theorem links
    (hs : ∀ x y : Y, ∀ r s : ℝ, 0 < r → 0 < s → dist x y < r + s →
      ∃ z, dist x z < r ∧ dist z y < s)
    (x y : Y) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hd : dist x y < (n:ℝ) * δ) :
    ∃ z : ℕ → Y, z 0 = x ∧ z n = y ∧ ∀ i < n, dist (z i) (z (i+1)) < δ := by
  induction n generalizing y with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hd
    exact (dist_nonneg.not_gt hd).elim
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun i => if i = 0 then x else y,rfl,rfl,fun i hi => ?_⟩
      rw [show i = 0 by omega]
      simpa using hd
    obtain ⟨v,hv,hvy⟩ := hs x y _ _ (by positivity) hδ hd
    obtain ⟨z,hx,hz,hl⟩ := ih v hv
    refine ⟨fun i => if i ≤ n then z i else y,by simp [hx],by simp,fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
    · simpa only [if_pos hi'.le,if_pos (Nat.succ_le_of_lt hi')] using hl i hi'
    · simpa [hz] using hvy

private theorem chains_of_split
    (hs : ∀ x y : Y, ∀ r s : ℝ, 0 < r → 0 < s → dist x y < r + s →
      ∃ z, dist x z < r ∧ dist z y < s) : Flat.Chains Y := by
  intro x R hR y hy h hh
  obtain ⟨n,hn⟩ := exists_nat_gt (R / h)
  have hn' : 0 < (n:ℝ) := (div_pos hR hh).trans hn
  have he : (n:ℝ) * (R / n) = R := mul_div_cancel₀ _ hn'.ne'
  obtain ⟨z,hx,hz,hl⟩ := links hs x y n (div_pos hR hn') ((mem_ball'.mp hy).trans_eq he.symm)
  have hsmall : R / n < h := by rwa [div_lt_iff₀ hn',mul_comm,← div_lt_iff₀ hh]
  refine ⟨n,z,hx,hz,fun i hi => (hl i hi).trans hsmall,?_⟩
  have hn₀ : 0 < n := by exact_mod_cast hn'
  have hne : (range n).Nonempty := ⟨0,mem_range.mpr hn₀⟩
  refine (sum_lt_sum_of_nonempty hne (fun i hi => hl i (mem_range.mp hi))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,he]

end Split

namespace Realization

universe u v w
local notation "I" => 𝓘(ℝ, X)

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v} {S : Samples hg p r₀ ε A}
    {Y : Type w} [MetricSpace Y]

private theorem upper_tail (R : Realization S Y) (a b : A) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ u ∈ ball 0 (2 * (r₀/10)), ∀ v ∈ ball 0 (2 * (r₀/10)),
      dist (R.F a u) (R.F b v) < S.pair a b j (u,v) + η := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (R.uniform a b) η hη] with j hj u hu v hv
  have he := hj (u,v) ⟨hu,hv⟩
  rw [Real.dist_eq] at he
  exact (sub_lt_iff_lt_add'.mp (abs_lt.mp he).2)

variable [∀ j, T2Space (M j)]

private theorem split_pair (R : Realization S Y) (a b : A)
    {u v : X} (hu : u ∈ ball 0 (2 * (r₀/10))) (hv : v ∈ ball 0 (2 * (r₀/10)))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hd : dist (R.F a u) (R.F b v) < r+s) :
    ∃ z, dist (R.F a u) z < r ∧ dist z (R.F b v) < s := by
  let D := dist (R.F a u) (R.F b v)
  let η := min (min r s) ((r+s-D)/2) / 2
  have hε := sub_pos.mpr hd
  have hη : 0 < η := by unfold η D; positivity
  have hmr := min_le_left (min r s) ((r+s-D)/2)
  have hmd := min_le_right (min r s) ((r+s-D)/2)
  have hr' : 0 < r-η := by unfold η; linarith [min_le_left r s]
  have hs' : 0 < s-η := by unfold η; linarith [min_le_right r s]
  have hd' : D < r-η + (s-η) := by unfold η; change D < _ at hd; linarith
  let d := dist R.pX (R.F a u)
  obtain ⟨n,hn⟩ := exists_nat_gt (d + 1 + r)
  have h₀ : (0 : X) ∈ ball 0 (2 * (r₀/10)) := mem_ball_self (by have := S.positive; positivity)
  have hp := (R.pair_tendsto S.labels.base a h₀ hu).eventually
    (gt_mem_nhds (show dist R.pX (R.F a u) < d + 1 from lt_add_of_pos_right _ zero_lt_one))
  have hxy := (R.pair_tendsto a b hu hv).eventually (gt_mem_nhds hd')
  have herr := eventually_all.mpr fun c : S.labels.level n =>
    (R.upper_tail a c.val hη).and (R.upper_tail c.val b hη)
  obtain ⟨j,hj,ha,hb,hpx,hxy,he⟩ :=
    ((eventually_ge_atTop (S.labels.threshold n)).and
      ((eventually_ge_atTop (S.labels.start a)).and ((eventually_ge_atTop (S.labels.start b)).and
        (hp.and (hxy.and herr))))).exists
  have hbase := (S.labels.start_le (S.labels.nested (Nat.zero_le n) S.labels.first)).trans hj
  rw [S.pair_eq hbase ha,S.symm_zero,S.base] at hpx
  rw [S.pair_eq ha hb] at hxy
  letI : MetricSpace (M j) := (hg j).metric
  let xj := (S.chart a j ha).symm u
  let yj := (S.chart b j hb).symm v
  obtain ⟨z,hxz,hzy⟩ := split_segment (hg j).approximate_segments xj yj hr' hs' hxy
  have hz : z ∈ (hg j).spatialBall (p j) (n+1) := by
    rw [(hg j).spatialBall_connected]
    change dist (p j) z < (n:ℝ) + 1
    change dist (p j) xj < d + 1 at hpx
    exact (dist_triangle _ xj _).trans_lt (by linarith)
  obtain ⟨c,hc,t,ht,hzt⟩ := S.cover_small n j hj hz
  have ht' : t ∈ ball 0 (2 * (r₀/10)) := ball_subset_ball (by linarith [S.positive]) ht
  have hc' := (S.labels.start_le hc).trans hj
  have he₁ := (he ⟨c,hc⟩).1 u hu t ht'
  have he₂ := (he ⟨c,hc⟩).2 t ht' v hv
  rw [S.pair_eq ha hc',hzt] at he₁
  rw [S.pair_eq hc' hb,hzt] at he₂
  refine ⟨R.F c t,he₁.trans ?_,he₂.trans ?_⟩
  · exact lt_sub_iff_add_lt.mp hxz
  · exact lt_sub_iff_add_lt.mp hzy

/-- Condition (2) uses only sample charts and their realized distances.
It does not require the volume lower bound for condition (3). -/
theorem chains (R : Realization S Y) : Flat.Chains Y := by
  apply chains_of_split
  intro x y r s hr hs h
  obtain ⟨a,u,hu,rfl⟩ := R.cover x
  obtain ⟨b,v,hv,rfl⟩ := R.cover y
  exact R.split_pair a b hu hv hr hs h

end Realization
end Curvature.Harmonic
