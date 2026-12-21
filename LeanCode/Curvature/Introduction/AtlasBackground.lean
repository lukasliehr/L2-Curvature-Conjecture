import Curvature.Elliptic.DifferenceQuotient.LocalBounds
import Curvature.Geometry.Atlas
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Compact charts and real intervals

Remark 134.1 (`st:a3-initial-atlas:background`). The finite chart cover
retains a smooth extension across each closed coordinate ball. Compact
ellipticity uses both extrema on the product with the unit sphere.
-/

open Filter Metric Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Introduction.AtlasBackground

section Charts

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {χ : OpenPartialHomeomorph M E} {p : M} {K : Set M}

theorem compact_of_closed_bounded {A : Set E} (hc : IsClosed A) (hb : Bornology.IsBounded A) :
    IsCompact A := by
  letI := FiniteDimensional.proper_real E
  exact Metric.isCompact_of_isClosed_isBounded hc hb

/-- An open ball inside the chart, with a second concentric ball
providing a neighbourhood of its compact closure. -/
theorem chart_ball (hχ : χ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) (hp : p ∈ χ.source) :
    ∃ (r : ℝ) (ψ : OpenPartialHomeomorph M E),
      0 < r ∧ ball (χ p) (2*r) ⊆ χ.target ∧
      IsCompact (closedBall (χ p) r) ∧ closedBall (χ p) r ⊆ χ.target ∧
      ψ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M ∧ ψ.source = χ.source ∩ χ ⁻¹' ball (χ p) r ∧
      ψ.target = ball (χ p) r ∧ (ψ : M → E) = χ ∧ (ψ.symm : E → M) = χ.symm := by
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp χ.open_target (χ p) (χ.map_source hp)
  let r := ε/2
  have hr : 0 < r := half_pos hε
  have hb : ball (χ p) (2*r) ⊆ χ.target := by rwa [show 2*r = ε by unfold r; ring]
  have hc : closedBall (χ p) r ⊆ χ.target :=
    (closedBall_subset_ball (by linarith : r < 2*r)).trans hb
  let U := χ.source ∩ χ ⁻¹' ball (χ p) r
  let ψ := χ.restrOpen U (χ.isOpen_inter_preimage isOpen_ball)
  have ht : ψ.target = ball (χ p) r := by
    ext y
    change y ∈ χ.target ∩ χ.symm ⁻¹' U ↔ _
    constructor
    · rintro ⟨hy,_,h⟩
      change χ (χ.symm y) ∈ ball (χ p) r at h
      rwa [χ.right_inv hy] at h
    · intro hy
      have hy' := hc (ball_subset_closedBall hy)
      exact ⟨hy',χ.map_target hy',show χ (χ.symm y) ∈ ball (χ p) r by rwa [χ.right_inv hy']⟩
  have ha : ψ ∈ maximalAtlas 𝓘(ℝ, E) ∞ M := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    exact ⟨(contMDiffOn_of_mem_maximalAtlas hχ).mono (show ψ.source ⊆ χ.source from inter_subset_left),
      (contMDiffOn_symm_of_mem_maximalAtlas hχ).mono (show ψ.target ⊆ χ.target from inter_subset_left)⟩
  refine ⟨r,ψ,hr,hb,compact_of_closed_bounded isClosed_closedBall isBounded_closedBall,hc,
    ha,?_,ht,rfl,rfl⟩
  exact inter_eq_self_of_subset_right (show U ⊆ χ.source from inter_subset_left)

theorem finite_ball_cover (hK : IsCompact K) :
    ∃ (r : K → ℝ) (ψ : K → OpenPartialHomeomorph M E) (t : Finset K),
      K ⊆ ⋃ x ∈ t, (ψ x).source ∧ ∀ x : K,
        let χ := chartAt E x.val
        0 < r x ∧ ball (χ x) (2*r x) ⊆ χ.target ∧
        IsCompact (closedBall (χ x) (r x)) ∧ closedBall (χ x) (r x) ⊆ χ.target ∧
        ψ x ∈ maximalAtlas 𝓘(ℝ, E) ∞ M ∧ (ψ x).source = χ.source ∩ χ ⁻¹' ball (χ x) (r x) ∧
        (ψ x).target = ball (χ x) (r x) ∧ (ψ x : M → E) = χ ∧ ((ψ x).symm : E → M) = χ.symm := by
  choose r ψ h using fun x : K =>
    chart_ball (chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) x.val) (mem_chart_source E x.val)
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun x : K => (ψ x).source)
    (fun x => (ψ x).open_source) (by
      intro x hx
      let p : K := ⟨x,hx⟩
      apply mem_iUnion.mpr
      refine ⟨p, ?_⟩
      rw [(h p).2.2.2.2.2.1]
      exact ⟨mem_chart_source E x,mem_ball_self (h p).1⟩)
  exact ⟨r,ψ,t,ht,h⟩

end Charts

theorem extrema {X : Type*} [TopologicalSpace X] {K : Set X} {f : X → ℝ}
    (hk : IsCompact K) (hn : K.Nonempty) (hf : ContinuousOn f K) :
    (∃ x ∈ K, IsMinOn f K x) ∧ (∃ x ∈ K, IsMaxOn f K x) :=
  ⟨hk.exists_isMinOn hn hf, hk.exists_isMaxOn hn hf⟩

/-- Both quadratic bounds use the same constant. This includes the
zero vector and any compact subset of the original chart image. -/
theorem matrix_bounds {d : ℕ} {K : Set (Sobolev.Domain d)}
    {G : Sobolev.Domain d → Matrix (Fin d) (Fin d) ℝ}
    (hk : IsCompact K) (hc : ContinuousOn G K) (hp : ∀ x ∈ K, (G x).PosDef) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ K, ∀ v : Sobolev.Domain d,
      L⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ G x *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ G x *ᵥ v.ofLp ≤ L * ‖v‖ ^ 2 := by
  obtain ⟨a,b,ha,_,h⟩ := Elliptic.DifferenceQuotient.compact_ellipticity hk hc hp
  let L := max 1 (max a⁻¹ b)
  have hlo : L⁻¹ ≤ a := inv_le_of_inv_le₀ ha ((le_max_left _ _).trans (le_max_right _ _))
  have hhi : b ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,le_max_left _ _,fun x hx v => ?_⟩
  rw [matrix_form_inner, real_inner_comm]
  exact ⟨(mul_le_mul_of_nonneg_right hlo (sq_nonneg _)).trans (h x hx v).1,
    (h x hx v).2.trans (mul_le_mul_of_nonneg_right hhi (sq_nonneg _))⟩

section Intervals

variable {a b : ℝ} {f : ℝ → ℝ}

theorem slope (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ u ∈ Ioo a b, deriv f u = (f b - f a)/(b-a) :=
  exists_deriv_eq_slope f hab hc hd

theorem positive_increment (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hp : ∀ u ∈ Ioo a b, 0 < deriv f u) :
    f a < f b := by
  obtain ⟨u,hu,he⟩ := slope hab hc hd
  have h := hp u hu
  rw [he, lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at h
  exact sub_pos.mp h

theorem intermediate (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) :
    Icc (f a) (f b) ⊆ f '' Icc a b := intermediate_value_Icc hab hc

def zeroExtend (u : Icc a b → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Icc a b then u ⟨x,hx⟩ else 0

theorem continuous_zeroExtend {u : Icc a b → ℝ} (hu : Continuous u) :
    ContinuousOn (zeroExtend u) (Icc a b) := by
  rw [continuousOn_iff_continuous_restrict]
  convert hu using 1
  funext x
  simp [restrict,zeroExtend,x.property]

theorem derivative_zeroExtend {u : Icc a b → ℝ} (he : ∀ x : Icc a b, f x = u x)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hd : HasDerivAt f y x) :
    HasDerivAt (zeroExtend u) y x := by
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
  simp [zeroExtend,hz,he ⟨z,hz⟩]

end Intervals
end Curvature.Introduction.AtlasBackground
