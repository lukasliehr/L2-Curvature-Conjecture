import Curvature.Final.CoreCover.Affine
import Curvature.Introduction.Development.EndCurvature.Coordinates
import Curvature.WaveAtlas.Atlas.Bounds

/-!
# Finite core charts with uniform derivatives

Lemma 133.17 (`st:fd204-2:core-cover`). Around every point of the compact
set take a small ball in one of the given charts and dilate it to radius
two. Finitely many unit balls cover. The selection uses only the compact
set and the chart domains, so one finite family serves all the fields of
the family and all orders of differentiation.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Final
open Harmonic (X metricMatrix)
open RicciCoordinates (Mat)
open Restart (D)
open Weighted (unweightedNorm)
open Weighted.TensorChange (Comparable)

local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

/-- Charts onto the ball of radius two, extended across the compact
closures of their domains. The unit balls cover `Q`. -/
structure CoreCharts (Q : Set M) (N : ℕ) where
  chart : Fin N → OpenPartialHomeomorph M X
  atlas : ∀ i, chart i ∈ maximalAtlas I ∞ M
  target : ∀ i, (chart i).target = ball (0:X) 2
  extension : ∀ i, WaveAtlas.ChartExtension (chart i)
  cover : Q ⊆ ⋃ i, (chart i).source ∩ chart i ⁻¹' ball (0:X) 1

/-- The given open cover with one ellipticity bound and, at each order,
one pointwise bound for both arrays on the full chart images. -/
structure UniformCover {S κ : Type*} (Q : Set M) (g k : S → BilinearField I M)
    (ξ : κ → OpenPartialHomeomorph M X) : Prop where
  atlas : ∀ a, ξ a ∈ maximalAtlas I ∞ M
  cover : Q ⊆ ⋃ a, (ξ a).source
  elliptic : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ a s, ∀ x ∈ (ξ a).target,
    Comparable (metricMatrix (ξ a) (g s) x) Λ⁻¹ Λ
  bounds : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ a s, ∀ x ∈ (ξ a).target,
    ‖D j (metricMatrix (ξ a) (g s)) x‖ ≤ B ∧ ‖D j (metricMatrix (ξ a) (k s)) x‖ ≤ B

theorem comparable_smul {G : Mat 3} {Λ d s : ℝ} (hΛ : 0 < Λ) (hd : 0 < d) (hds : d ≤ s)
    (hs : s ≤ 1) (h : Comparable G Λ⁻¹ Λ) :
    Comparable (s^2 • G) (Λ / d^2)⁻¹ (Λ / d^2) := by
  intro u
  obtain ⟨hl,hu⟩ := h u
  have hq := sq_nonneg ‖u‖
  have h₁ : d^2 ≤ s^2 := pow_le_pow_left₀ hd.le hds 2
  have h₂ : s^2 ≤ 1 := pow_le_one₀ (hd.le.trans hds) hs
  have h₃ : Λ ≤ Λ / d^2 := le_div_self hΛ.le (by positivity) (h₁.trans h₂)
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,inv_div]
  constructor
  · calc d^2 / Λ * ‖u‖^2 = d^2 * (Λ⁻¹ * ‖u‖^2) := by ring
      _ ≤ s^2 * (Λ⁻¹ * ‖u‖^2) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (sq_nonneg s)
  · calc s^2 * (u.ofLp ⬝ᵥ G *ᵥ u.ofLp) ≤ s^2 * (Λ * ‖u‖^2) :=
          mul_le_mul_of_nonneg_left hu (sq_nonneg s)
      _ ≤ 1 * (Λ * ‖u‖^2) := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right h₃ hq

private theorem norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} (hf : ContDiffOn ℝ ∞ f (Weighted.ball 2)) (m : ℕ) {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j)
    (hb : ∀ j, ∀ x ∈ Weighted.ball 2, ‖D j f x‖ ≤ B j) :
    unweightedNorm (Weighted.ball 2) m f ≤ ENNReal.ofReal
      √((volume (Weighted.ball 2 : Set X)).toReal * ∑ j ∈ Finset.range (m+1), B j ^ 2) := by
  have hv : volume (Weighted.ball 2 : Set X) ≠ ⊤ := by
    rw [WaveAtlas.ball_eq]
    exact measure_ball_lt_top.ne
  have h := Restart.smooth_norms hf m ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hv).ge
    (fun j _ => hB j) (fun j _ => hb j)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp (h.trans_eq ?_)
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]

variable [IsManifold I ∞ M]

/-- Every ordered derivative on the unit scale obeys the original bound. -/
theorem ballChart_derivative {ξ : OpenPartialHomeomorph M X} (hξ : ξ ∈ maximalAtlas I ∞ M)
    {c : X} {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hb : ball c (s*2) ⊆ ξ.target)
    (k : BilinearField I M) (j : ℕ) {B : ℝ}
    (h : ∀ x ∈ ξ.target, ‖D j (metricMatrix ξ k) x‖ ≤ B) {y : X} (hy : y ∈ ball (0:X) 2) :
    ‖D j (metricMatrix (ballChart ξ c hs 2) k) y‖ ≤ B := by
  rw [D_congr isOpen_ball (ballChart_matrix hs hξ hb k) j hy,D_affine,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hh := h _ (hb (affine_mem hs hy))
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (mul_le_one₀ (pow_le_one₀ hs.le hs') (by positivity) (pow_le_one₀ hs.le hs'))).trans hh

variable [T2Space M] {S κ : Type*} {Q : Set M} {g k : S → BilinearField I M}
    {ξ : κ → OpenPartialHomeomorph M X}

theorem core_cover (hQ : IsCompact Q) (hn : Q.Nonempty) (hg : ∀ s, IsRiemannian I (g s))
    (hk : ∀ s, Atlas.SmoothEntries Initial.basis (k s)) (hc : UniformCover Q g k ξ) :
    ∃ (N : ℕ) (A : CoreCharts Q N), 0 < N ∧
      (∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ s i, ∀ x ∈ ball (0:X) 2,
        Comparable (metricMatrix (A.chart i) (g s) x) Λ⁻¹ Λ) ∧
      ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s i,
        unweightedNorm (Weighted.ball 2) (q+1) (fun x => metricMatrix (A.chart i) (g s) x - 1) +
          unweightedNorm (Weighted.ball 2) q (metricMatrix (A.chart i) (k s)) ≤
            ENNReal.ofReal C := by
  have h₀ (p : Q) : ∃ a, p.val ∈ (ξ a).source := mem_iUnion.mp (hc.cover p.property)
  choose a ha using h₀
  have h₁ (p : Q) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ball (ξ (a p) p.val) (s*4) ⊆ (ξ (a p)).target := by
    obtain ⟨ε,hε,hb⟩ := isOpen_iff.mp (ξ (a p)).open_target _ ((ξ (a p)).map_source (ha p))
    refine ⟨min 1 (ε/4),by positivity,min_le_left _ _,(ball_subset_ball ?_).trans hb⟩
    linarith [min_le_right 1 (ε/4)]
  choose s hs hs' hb using h₁
  have hb₂ (p : Q) : ball (ξ (a p) p.val) (s p*2) ⊆ (ξ (a p)).target :=
    (ball_subset_ball (by linarith [hs p])).trans (hb p)
  let φ (p : Q) := ballChart (ξ (a p)) (ξ (a p) p.val) (hs p) 2
  have hφ (p : Q) : φ p ∈ maximalAtlas I ∞ M := ballChart_atlas (hs p) (hc.atlas _)
  have ht (p : Q) : (φ p).target = ball 0 2 := ballChart_target (hs p) (hb₂ p)
  obtain ⟨t,hcover⟩ := hQ.elim_finite_subcover
    (fun p : Q => (φ p).source ∩ φ p ⁻¹' ball 0 1)
    (fun p => (φ p).continuousOn.isOpen_inter_preimage (φ p).open_source isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,ballChart_inner (hs _) one_le_two (ha ⟨x,hx⟩)
      (mem_ball_self (by linarith [hs ⟨x,hx⟩]))⟩)
  have hne : t.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨p,hp⟩ := mem_iUnion.mp (hcover hx)
    exact ⟨p,(mem_iUnion.mp hp).choose⟩
  let e := t.equivFin
  let A : CoreCharts Q t.card := {
    chart i := φ (e.symm i).val
    atlas i := hφ _
    target i := ht _
    extension i := ballChart_extension (hs _) (hc.atlas _) (by norm_num) (hb _)
    cover x hx := by
      obtain ⟨p,hp⟩ := mem_iUnion.mp (hcover hx)
      obtain ⟨hp,hx⟩ := mem_iUnion.mp hp
      refine mem_iUnion.mpr ⟨e ⟨p,hp⟩,?_⟩
      rwa [e.symm_apply_apply] }
  refine ⟨t.card,A,hne.card_pos,?_,fun q => ?_⟩
  · obtain ⟨Λ,hΛ,he⟩ := hc.elliptic
    obtain ⟨p₀,-,hp₀⟩ := t.exists_min_image s hne
    have hΛ' := zero_lt_one.trans_le hΛ
    refine ⟨Λ / s p₀^2,hΛ.trans (le_div_self hΛ'.le (pow_pos (hs p₀) 2)
      (pow_le_one₀ (hs p₀).le (hs' p₀))),fun u i x hx => ?_⟩
    let p := (e.symm i).val
    have h := ballChart_matrix (hs p) (hc.atlas _) (hb₂ p) (g u) hx
    change Comparable (metricMatrix (φ p) (g u) x) _ _
    rw [h]
    exact comparable_smul hΛ' (hs p₀) (hp₀ p (e.symm i).property) (hs' p)
      (he _ u _ (hb₂ p (affine_mem (hs p) hx)))
  · choose B hB hbd using hc.bounds
    let V := (volume (Weighted.ball 2 : Set X)).toReal
    refine ⟨√(V * ∑ j ∈ Finset.range (q+1+1), (B j + √3)^2) +
      √(V * ∑ j ∈ Finset.range (q+1), (B j)^2),by positivity,fun u i => ?_⟩
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    let p := (e.symm i).val
    have hd := Development.EndCurvature.chart_data (hg u) (hφ p)
      ((Tensor.regularOn_ofFormField_iff Initial.basis).mpr (hk u))
    rw [ht p,← WaveAtlas.ball_eq] at hd
    have hmem {x : X} (hx : x ∈ Weighted.ball 2) : x ∈ ball (0:X) 2 :=
      (WaveAtlas.ball_eq 2).le hx
    refine add_le_add (norm_bound (hd.metric.sub contDiffOn_const) (q+1)
      (fun j => add_nonneg (hB j) (Real.sqrt_nonneg 3)) fun j x hx => ?_)
      (norm_bound hd.second q hB fun j x hx => ballChart_derivative (hc.atlas _) (hs p) (hs' p)
        (hb₂ p) (k u) j (fun y hy => (hbd j _ u y hy).2) (hmem hx))
    have h := ballChart_derivative (hc.atlas _) (hs p) (hs' p) (hb₂ p) (g u) j
      (fun y hy => (hbd j _ u y hy).1) (hmem hx)
    cases j with
    | zero =>
      rw [Restart.D,Harmonic.LimitNotation.classicalArray_zero] at h ⊢
      refine (norm_sub_le _ _).trans (add_le_add h (le_of_eq ?_))
      rw [← Real.sqrt_sq (norm_nonneg (1 : Mat 3)),frobenius_norm_sq]
      congr 1
      simp [Matrix.one_apply]
    | succ j =>
      rw [D_sub_const]
      exact h.trans (le_add_of_nonneg_right (Real.sqrt_nonneg 3))

end Curvature.Final
