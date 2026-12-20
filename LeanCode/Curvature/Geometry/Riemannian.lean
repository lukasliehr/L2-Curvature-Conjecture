import Curvature.Geometry.MetricAtlas
import Curvature.LinearAlgebra.Diagonal
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Smooth entries and the Riemannian metric bundle

The second assertion of `st:xb-010:chart-differential`. The two fibre arguments are
both transformed by the inverse of the coordinate differential. The boundedness
condition follows from an orthonormal basis, also when the fibre dimension is zero.
-/

open Filter Module Set IsManifold Bundle FiberBundle Bornology
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Atlas

open Chart

/-- A positive definite form gives a bounded unit ball in every finite-dimensional
topological vector space. Coordinates in an orthonormal basis are all bounded by one. -/
theorem bounded_unit {T : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    [IsTopologicalAddGroup T] [ContinuousSMul ℝ T] [FiniteDimensional ℝ T]
    (B : LinearMap.BilinForm ℝ T) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) : IsVonNBounded ℝ {v | B v v < 1} := by
  obtain ⟨b, hb⟩ := exists_ortho_frame (B := B) hs hp rfl
  let L := b.equivFun.symm.toLinearMap.toContinuousLinearMap
  apply ((NormedSpace.isVonNBounded_ball ℝ _ 1).image L).subset
  intro v hv
  refine ⟨b.equivFun v, ?_, b.equivFun.symm_apply_apply v⟩
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one, b.equivFun_apply]
  intro i
  have H := Finset.single_le_sum (f := fun j => (b.repr v j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← hb.squared] at H
  rw [Real.norm_eq_abs]
  exact abs_lt.mpr ⟨by nlinarith [show B v v < 1 from hv],
    by nlinarith [show B v v < 1 from hv]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} {p q : M}

local notation "T" => TangentSpace 𝓘(ℝ, E) (M := M)
local notation "B" => (fun x : M => T x →L[ℝ] T x →L[ℝ] ℝ)
local notation "D" => (fun x : M => T x →L[ℝ] ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- In a tangent trivialization the two arguments use the same inverse differential. -/
theorem preferred_eval (g : BilinearField 𝓘(ℝ, E) M) (hq : q ∈ (chartAt E p).source)
    (v w : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) B p (TotalSpace.mk' _ q (g q))).2 v w =
      coefficients (chartAt E p) g (chartAt E p q) v w := by
  let e := trivializationAt E T p
  let d := trivializationAt (E →L[ℝ] ℝ) D p
  have hD : q ∈ d.baseSet := by
    change q ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x => T x →L[ℝ] Bundle.Trivial M ℝ x) p).baseSet
    rw [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
    exact ⟨hq, by simp⟩
  have hi (u : E) : e.symmL ℝ q u =
      (differential (chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) p) hq).symm u := by
    apply (differential (chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) p) hq).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have he : q ∈ e.baseSet := by simpa [e] using hq
    have H := e.continuousLinearMapAt_symmL (R := ℝ) he u
    unfold e at H
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hq] at H
    exact H
  change d.continuousLinearMapAt ℝ q (g q (e.symmL ℝ q v)) w = _
  rw [d.continuousLinearMapAt_apply_of_mem ℝ hD]
  change ((trivializationAt ℝ (Bundle.Trivial M ℝ) p).continuousLinearMapAt ℝ q)
    (g q (e.symmL ℝ q v) (e.symmL ℝ q w)) = _
  have hU : q ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) p).baseSet := by simp
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hU,
    Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Bundle.Trivial M ℝ) p)]
  rw [hi v, hi w]
  exact (coefficients_apply (chart_mem_maximalAtlas p) hq g v w).symm

/-- Smoothness of the metric section in mathlib's bundle. -/
def SmoothSection (g : BilinearField 𝓘(ℝ, E) M) : Prop :=
  ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) p (g p))

set_option backward.isDefEq.respectTransparency false in
theorem smoothSection_iff {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) :
    SmoothSection g ↔ SmoothEntries b g := by
  rw [smoothEntries_iff_preferred b]
  unfold SmoothSection ContMDiff
  apply forall_congr'
  intro p
  rw [contMDiffAt_section]
  let X := chartAt E p
  let k := coefficients X g
  let t (q : M) := (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) B p (TotalSpace.mk' _ q (g q))).2
  have hx : p ∈ X.source := mem_chart_source E p
  have ht : t =ᶠ[𝓝 p] (k ∘ X) := by
    filter_upwards [X.open_source.mem_nhds hx] with q hq
    ext v w
    exact preferred_eval g hq v w
  have hX := chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) p
  constructor
  · intro h
    have H : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ t (X.symm (X p)) := by
      rw [X.left_inv hx]; exact h
    have h₁ := H.comp (X p) (contMDiffAt_symm_of_mem_maximalAtlas hX (X.map_source hx))
    apply (contMDiffAt_iff_contDiffAt.mp h₁).congr_of_eventuallyEq
    filter_upwards [X.open_target.mem_nhds (X.map_source hx)] with y hy
    ext v w
    have h₂ := preferred_eval g (X.map_target hy) v w
    change t (X.symm y) v w = k (X (X.symm y)) v w at h₂
    rw [X.right_inv hy] at h₂
    exact h₂.symm
  · intro h
    exact ((contMDiffAt_iff_contDiffAt.mpr h).comp p
      (contMDiffAt_of_mem_maximalAtlas hX hx)).congr_of_eventuallyEq ht

/-- Part 2, Lemma 10.2. The same field supplies all the fields of the smooth
Riemannian metric structure precisely when its coordinate coefficients are smooth. -/
theorem smoothEntries_iff_riemannianMetric {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (hs : ∀ p u v, g p u v = g p v u) (hp : ∀ p v, v ≠ 0 → 0 < g p v v) :
    SmoothEntries b g ↔ ∃ G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E T, G.inner = g := by
  rw [← smoothSection_iff b]
  constructor
  · intro h
    refine ⟨⟨g, hs, hp, fun p => ?_, h⟩, rfl⟩
    letI : FiniteDimensional ℝ (T p) :=
      (differential (chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) p)
        (mem_chart_source E p)).symm.toLinearEquiv.finiteDimensional
    exact bounded_unit (g p).toBilinForm (hs p) (hp p)
  · rintro ⟨G, rfl⟩
    exact G.contMDiff

end Curvature.Atlas
