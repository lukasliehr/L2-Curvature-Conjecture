import Curvature.Harmonic.Compactness.Finite.Tail
import Curvature.Harmonic.OpenCover

/-!
# The level-twelve covers for finite approximation

In `sc:harmonic:compactness-theorem` the real and limiting balls of
radius ten use the same finite labels. The cutoff is one throughout the
coordinate ball of radius s/2, strictly larger than the covering radius.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.Compactness
open Approximation Transition

local notation "I" => 𝓘(ℝ, X)
universe u v

private theorem sum_ge_one {B N : Type*} [Fintype B] [TopologicalSpace N]
    (C : B → OpenPartialHomeomorph N X) {s : ℝ} (hs : 0 < s)
    (ht : ∀ a, (C a).target = ball 0 (2*s)) {ψ : X → ℝ}
    (hsup : tsupport ψ ⊆ ball 0 s) (hψ : ∀ x, ψ x ∈ Icc (0:ℝ) 1)
    (hone : EqOn ψ (fun _ => 1) (ball 0 (s/2)))
    {x : N} (hx : ∃ a : B, x ∈ (C a).symm '' ball 0 (s/2)) :
    1 ≤ ∑ a, extend (C a) s ψ x := by
  obtain ⟨a,y,hy,rfl⟩ := hx
  have ha : y ∈ (C a).target := by
    rw [ht]
    exact ball_subset_ball (by linarith) hy
  have he : extend (C a) s ψ ((C a).symm y) = 1 := (extend_symm hsup ha).trans (hone hy)
  refine he.ge.trans (Finset.single_le_sum (f := fun b => extend (C b) s ψ ((C a).symm y))
    ?_ (Finset.mem_univ _))
  exact fun b _ => indicator_nonneg (fun z _ => (hψ (C b z)).1) _

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v} {S : Samples hg p r₀ ε A}
    {R : Realization S X} {χ : A → OpenPartialHomeomorph X X} {G : A → FixedChart.MetricField}
    {ψ : X → ℝ}

theorem sample_sum (hsup : tsupport ψ ⊆ ball 0 (r₀/10)) (hψ : ∀ x, ψ x ∈ Icc (0:ℝ) 1)
    (hone : EqOn ψ (fun _ => 1) (ball 0 ((r₀/10)/2)))
    (j : ℕ) (hj : S.labels.threshold 11 ≤ j) (x : M j)
    (hx : x ∈ closedBall (hg j) (p j) 10) :
    1 ≤ ∑ a : S.labels.level 11,
      extend (smallChart S a j ((S.labels.start_le a.property).trans hj)) (r₀/10) ψ x := by
  let C := fun a : S.labels.level 11 => smallChart S a j ((S.labels.start_le a.property).trans hj)
  refine sum_ge_one C (by linarith [S.positive]) (fun a => smallChart_target _ _ _ _)
    hsup hψ hone ?_
  obtain ⟨a,ha,y,hy,hx'⟩ := mem_iUnion₂.mp (S.prelimit_cover 11 j (by norm_num) hj hx)
  exact ⟨⟨a,ha⟩,y,ball_subset_ball (by linarith [S.positive]) hy,hx'⟩

theorem limit_sum (h0 : R.pX = 0) (hχ : Charts R χ G)
    (hsup : tsupport ψ ⊆ ball 0 (r₀/10)) (hψ : ∀ x, ψ x ∈ Icc (0:ℝ) 1)
    (hone : EqOn ψ (fun _ => 1) (ball 0 ((r₀/10)/2)))
    (x : X) (hx : x ∈ Metric.closedBall (0:X) 10) :
    1 ≤ ∑ a : S.labels.level 11, extend (χ a).symm (r₀/10) ψ x := by
  refine sum_ge_one (fun a : S.labels.level 11 => (χ a).symm) (by linarith [S.positive])
    (fun a => hχ.source a) hsup hψ hone ?_
  rw [← h0] at hx
  obtain ⟨a,ha,y,hy,hx'⟩ := mem_iUnion₂.mp (R.finite_cover 11 (by norm_num) hx)
  have he := hχ.agree a (closedBall_subset_ball (by linarith [S.positive]) hy)
  exact ⟨⟨a,ha⟩,y,closedBall_subset_ball (by linarith [S.positive]) hy,he.symm.trans hx'⟩

omit [∀ j, T2Space (M j)] in
theorem tail_distances (hχ : Charts R χ G) {a b : A} {k : ℕ}
    (ha : S.labels.start a ≤ k) (hb : S.labels.start b ≤ k) :
    TendstoUniformlyOn (fun n (yz : X × X) =>
      ((hg (k+n)).edist ((smallChart S a (k+n) (ha.trans (Nat.le_add_right k n))).symm yz.1)
        ((smallChart S b (k+n) (hb.trans (Nat.le_add_right k n))).symm yz.2)).toReal)
      (fun yz => dist (χ a yz.1) (χ b yz.2)) atTop
      (ball 0 (2*(r₀/10)) ×ˢ ball 0 (2*(r₀/10))) := by
  have ht := (R.uniform a b).seq_tendstoUniformlyOn (fun n => k+n)
    (tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id)
  refine (ht.congr_right (fun yz hy => congrArg₂ dist (hχ.agree a hy.1) (hχ.agree b hy.2))).congr ?_
  exact .of_forall fun n yz _ => S.pair_eq (ha.trans (Nat.le_add_right k n))
    (hb.trans (Nat.le_add_right k n)) yz.1 yz.2

end Curvature.Harmonic.Compactness
