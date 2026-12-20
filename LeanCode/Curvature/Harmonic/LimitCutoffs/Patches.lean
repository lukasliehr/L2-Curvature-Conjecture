import Curvature.Harmonic.Approximation.Tests
import Curvature.Harmonic.Approximation.Sum
import Curvature.Harmonic.ComposeCutoff
import Curvature.Harmonic.Transition.Maps

/-!
# Pulling back a transported test on two types of patches

For `st:fd019-2:cutoffs` use the actual transition wherever both charts
are defined. Outside the image of the compact support, uniform pair
distance convergence yields one tail on which the entire patch misses
the transported support.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.LimitCutoffs

open Approximation Transition
local notation "I" => 𝓘(ℝ, X)
universe u v w

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] {g : ∀ j, BilinearField I (M j)}
    {hg : ∀ j, IsRiemannian I (g j)} {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}
    {S : Samples hg p r₀ ε A} {a b : A} {φ : X → ℝ}
    {Y : Type w} [MetricSpace Y] {χ : A → OpenPartialHomeomorph X Y}

/-- Only the pair's common defining tail enters the pullback. -/
abbrev pullback (S : Samples hg p r₀ ε A) (a b : A) (φ : X → ℝ) (n : ℕ) :=
  extend (S.chart b (index S a b n) (start_right S a b n)) (r₀/10) φ ∘
    (S.chart a (index S a b n) (start_left S a b n)).symm

/-- Assumptions only on relatively compact parts of the overlap.
The smooth outer function will not need any bound on transition values. -/
def Transitions (S : Samples hg p r₀ ε A) (χ : A → OpenPartialHomeomorph X Y) (a b : A) : Prop :=
  ∀ V : Set X, IsOpen V → closure V ⊆ ((χ a).trans (χ b).symm).source →
    Mixed V (fun n => ⇑(pre S a b n)) ((χ a).trans (χ b).symm) ∧
    ∀ᶠ n in atTop, closure V ⊆ (pre S a b n).source

include S in
theorem test_target (b : A) (j : ℕ) (h : S.labels.start b ≤ j) :
    ball 0 (r₀/10) ⊆ (S.chart b j h).target :=
  (ball_subset_ball (by linarith [S.positive])).trans (S.buffer b j h)

variable [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)] {R : Realization S Y}

/-- At a point off the limiting support use a neighbourhood whose
image stays a positive distance from that support. -/
theorem off_support (hχ : ∀ a, (χ a).source = ball 0 (2*(r₀/10)))
    (ha : ∀ a, EqOn (R.F a) (χ a) (ball 0 (2*(r₀/10))))
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 (r₀/10))
    {z : X} (hz : z ∈ (χ a).source) (hout : χ a z ∉ (χ b) '' tsupport φ) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ Mixed V (pullback S a b φ) (extend (χ b).symm (r₀/10) φ ∘ χ a) := by
  have ht : ball 0 (r₀/10) ⊆ (χ b).source := by
    rw [hχ b]
    exact ball_subset_ball (by linarith [S.positive])
  have hc : IsClosed ((χ b) '' tsupport φ) :=
    (hk.isCompact.image_of_continuousOn ((χ b).continuousOn.mono (hs.trans ht))).isClosed
  obtain ⟨d,hd,hd'⟩ := Metric.isOpen_iff.mp hc.isOpen_compl (χ a z) hout
  let V := (χ a).source ∩ χ a ⁻¹' ball (χ a z) (d/2)
  have ho : IsOpen V := (χ a).isOpen_inter_preimage isOpen_ball
  have hv : V ⊆ ball 0 (2*(r₀/10)) := (inter_subset_left.trans (hχ a).subset)
  have hm : volume V < ⊤ := (measure_mono hv).trans_lt measure_ball_lt_top
  have sep (x : X) (hx : x ∈ V) (y : X) (hy : y ∈ tsupport φ) :
      d/2 < dist (χ a x) (χ b y) := by
    have hh : d ≤ dist (χ b y) (χ a z) :=
      le_of_not_gt fun h => hd' (mem_ball.mpr h) ⟨y,hy,rfl⟩
    have hl := hh.trans (dist_triangle (χ b y) (χ a x) (χ a z))
    rw [dist_comm (χ b y)] at hl
    linarith [show dist (χ a x) (χ a z) < d/2 from hx.2]
  refine ⟨V,ho,⟨hz,mem_ball_self (half_pos hd)⟩,?_⟩
  apply (Mixed.const ho hm (tendsto_const_nhds (x := (0:ℝ)))).congr ho
  · have H := (R.uniform a b).seq_tendstoUniformlyOn _ (index_tendsto S a b)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp H (d/2) (half_pos hd)] with n hn
    intro x hx
    symm
    apply extend_zero (test_target b _ (start_right S a b n))
    rintro ⟨y,hy,hyx⟩
    have hy' := (hχ b).subset (ht (hs hy))
    have he := hn (x,y) ⟨hv hx,hy'⟩
    let j := index S a b n
    letI := (hg j).metric
    rw [ha a (hv hx), ha b hy', S.pair_eq (start_left S a b n) (start_right S a b n),
      hyx, ← (hg j).metric_dist, dist_self, dist_zero_right, Real.norm_of_nonneg dist_nonneg] at he
    exact (sep x hx y hy).not_ge he.le
  · intro x hx
    symm
    apply extend_zero (χ := (χ b).symm) ht
    rintro ⟨y,hy,hyx⟩
    have he := sep x hx y hy
    change χ b y = χ a x at hyx
    rw [hyx, dist_self] at he
    exact (half_pos hd).not_ge he.le

section Overlap

omit [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)]
variable [ChartedSpace X Y]

private theorem transition_smooth (hχ : ∀ a, (χ a).symm ∈ maximalAtlas I ∞ Y)
    (a b : A) :
    ContDiffOn ℝ ∞ ((χ a).trans (χ b).symm) ((χ a).trans (χ b).symm).source := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (contMDiffOn_of_mem_maximalAtlas (hχ b)).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas (hχ a)).mono fun _ hx => hx.1) (fun _ hx => hx.2)

/-- The zero extension and the composed test agree on the entire
overlap. The limiting test may vanish even within this patch. -/
theorem on_overlap (hχ : ∀ a, (χ a).symm ∈ maximalAtlas I ∞ Y)
    (ht : Transitions S χ a b) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ ball 0 (r₀/10))
    {z : X} (hz : z ∈ ((χ a).trans (χ b).symm).source) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ Mixed V (pullback S a b φ) (extend (χ b).symm (r₀/10) φ ∘ χ a) := by
  let T := (χ a).trans (χ b).symm
  obtain ⟨d,hd,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (T.open_source.mem_nhds hz)
  let V := ball z d
  have hV : closure V ⊆ Metric.closedBall z d :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hk := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hV
  obtain ⟨hm,hp⟩ := ht V isOpen_ball (hV.trans hsub)
  have hc : ∀ᶠ n in atTop, ∃ U, IsOpen U ∧ closure V ⊆ U ∧ ContDiffOn ℝ ∞ (pre S a b n) U :=
    hp.mono fun n hn => ⟨_,(pre S a b n).open_source,hn,(pre_properties S a b n).1⟩
  have h := hm.comp_of_open isOpen_ball hk hc T.open_source (hV.trans hsub)
    (transition_smooth hχ a b) hφ
  refine ⟨V,isOpen_ball,mem_ball_self hd,h.congr isOpen_ball ?_ ?_⟩
  · filter_upwards [hp] with n hn
    intro x hx
    exact (extend_source (χ := S.chart b _ (start_right S a b n)) hs
      (hn (subset_closure hx)).2).symm
  · intro x hx
    exact (extend_source (χ := (χ b).symm) hs (hsub (hV (subset_closure hx))).2).symm

end Overlap

end Curvature.Harmonic.LimitCutoffs
