import Curvature.Optical.InducedConnection.Tensor
import Curvature.Geometry.Current.Tangent
import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Measure.ChartDensity.Induced

/-!
# Induced connection in manifold tangent fibres

The inclusion only needs a nondegenerate induced metric. Its source is
boundaryless, while the target may have a face. We work in the preferred
charts of the two Levi-Civita derivatives and keep the target side.
-/

open Filter Module Set Manifold Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Optical.InducedConnection

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {h : BilinearField J N} {j : M → N} {p : M}

/-- Orthogonal projection to the actual tangent space of the section. -/
def projection (hg : SmoothMetric I (inducedField I J j h)) (p : M)
    (z : TangentSpace J (j p)) : TangentSpace I p :=
  (hg.flat p).symm (((h (j p) z).comp (mfderiv I J j p)).toLinearMap)

omit [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
theorem projection_pair (hg : SmoothMetric I (inducedField I J j h)) (p : M)
    (z : TangentSpace J (j p)) (v : TangentSpace I p) :
    inducedField I J j h p (projection hg p z) v = h (j p) z (mfderiv I J j p v) :=
  hg.sharp_apply _ _

omit [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
theorem projection_tangent (hg : SmoothMetric I (inducedField I J j h)) (p : M)
    (v : TangentSpace I p) :
    projection hg p (mfderiv I J j p v) = v := by
  apply hg.nondegenerate p
  exact ContinuousLinearMap.ext fun w => projection_pair hg p _ w

omit [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
theorem projection_normal (hg : SmoothMetric I (inducedField I J j h)) (p : M)
    (z : TangentSpace J (j p)) (v : TangentSpace I p) :
    h (j p) (z - mfderiv I J j p (projection hg p z)) (mfderiv I J j p v) = 0 := by
  rw [map_sub, sub_apply, ← inducedField_apply, projection_pair, sub_self]

variable [I.Boundaryless]

/-- The given positive definiteness is enough to construct the intrinsic metric. -/
theorem induced_metric (hh : SmoothMetric J h) (hj : ContMDiff I J ∞ j)
    (hp : ∀ p u, u ≠ 0 → 0 < inducedField I J j h p u u) :
    IsRiemannian I (inducedField I J j h) := by
  refine ⟨smooth_inducedField hh (hj.mdifferentiable (by simp)) (chartExtensions_of_smooth hj)
    ?_, hp⟩
  intro p v w he
  by_contra hvw
  have hpos := hp p (v - w) (sub_ne_zero.mpr hvw)
  rw [map_sub (inducedField I J j h p), he, sub_self, zero_apply] at hpos
  exact (lt_irrefl _ hpos)

theorem chart (hg : SmoothMetric I (inducedField I J j h)) (hh : SmoothMetric J h)
    (hj : ContMDiff I J ∞ j) (p : M) :
    ∃ (f : E → F) (D : Set E) (V : Set F), ChartRepresentative I J j p (j p) p f D ∧
      D ⊆ (extChartAt I p).target ∧
      InChart f (hg.representative p) (hh.representative (j p)) D V := by
  obtain ⟨U, A⟩ := hg.representative_spec p
  obtain ⟨V, B⟩ := hh.representative_spec (j p)
  obtain ⟨f, W, R⟩ := chartExtensions_of_smooth hj p p (j p) A.source B.source
  let D := (extChartAt I p).target ∩ (U ∩ (W ∩ f ⁻¹' V))
  have hD : IsOpen D := (isOpen_extChartAt_target _).inter (A.metric.isOpen.inter
    (R.smooth.continuousOn.isOpen_inter_preimage R.isOpen B.metric.isOpen))
  have hm : f (extChartAt I p p) ∈ V := by rw [R.agrees _ A.source R.mem]; exact B.mem
  have hd : extChartAt I p p ∈ D := ⟨mem_extChartAt_target p, A.mem, R.mem, hm⟩
  have hw : D ⊆ W := fun _ hy => hy.2.2.1
  refine ⟨f, D, V, ⟨hD, hd, R.smooth.mono hw, fun z hz hy => R.mapsTo z hz (hw hy),
    fun z hz hy => R.agrees z hz (hw hy)⟩, inter_subset_left,
    A.metric.mono hD (fun _ hy => hy.2.1), B.metric, R.smooth.mono hw,
    fun _ hy => hy.2.2.2, ?_⟩
  intro y hy u v
  obtain ⟨z, hz, rfl⟩ := (extChartAt I p).surjOn hy.1
  obtain ⟨u, rfl⟩ := (chartD_invertible I hz).surjective u
  obtain ⟨v, rfl⟩ := (chartD_invertible I hz).surjective v
  have hv : f (extChartAt I p z) ∈ V := hy.2.2.2
  rw [R.agrees _ hz (hw hy)] at hv
  have hjz := (hj z).mdifferentiableAt (by simp)
  rw [A.eval hz hy.2.1, R.deriv hz (hw hy) hjz, R.deriv hz (hw hy) hjz, R.agrees _ hz (hw hy),
    B.eval (R.mapsTo _ hz (hw hy)) hv, inducedField_apply]

variable {f : E → F} {D : Set E} (R : ChartRepresentative I J j p (j p) p f D)

include R

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M]
    [IsManifold J ∞ N] [I.Boundaryless] in
theorem side (hD : D ⊆ (extChartAt I p).target) :
    ∀ᶠ y in 𝓝 (extChartAt I p p), f y ∈ (extChartAt J (j p)).target := by
  filter_upwards [R.isOpen.mem_nhds R.mem] with y hy
  obtain ⟨z, hz, rfl⟩ := (extChartAt I p).surjOn (hD hy)
  rw [R.agrees _ hz hy]
  exact (extChartAt J (j p)).map_source (R.mapsTo _ hz hy)

omit [I.Boundaryless] in
theorem projection_entry (hg : SmoothMetric I (inducedField I J j h)) (hh : SmoothMetric J h)
    (hj : ContMDiff I J ∞ j) (z : TangentSpace J (j p)) :
    chartD I p p (projection hg p z) =
      project (fderiv ℝ f (extChartAt I p p)) (hg.representative p (extChartAt I p p))
        (hh.representative (j p) (extChartAt J (j p) (j p))) (chartD J (j p) (j p) z) := by
  obtain ⟨_, A⟩ := hg.representative_spec p
  obtain ⟨_, B⟩ := hh.representative_spec (j p)
  apply (A.metric.invertible _ A.mem).injective
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := (chartD_invertible I A.source).surjective v
  rw [project_pair (A.metric.invertible _ A.mem), A.eval A.source A.mem, projection_pair,
    R.deriv A.source R.mem ((hj p).mdifferentiableAt (by simp)), B.eval B.source B.mem]

omit R in
/-- The induced Levi-Civita connection is the tangential projection of
the ambient one for any local extension. The directional vector is
arbitrary, and the two fields need only be differentiable at the point. -/
theorem vector (hg : SmoothMetric I (inducedField I J j h)) (hh : SmoothMetric J h)
    (hj : ContMDiff I J ∞ j) {Y : ∀ q : M, TangentSpace I q}
    {Z : ∀ q : N, TangentSpace J q} (hY : MDifferentiableAt I I.tangent (T% Y) p)
    (hZ : MDifferentiableAt J J.tangent (T% Z) (j p))
    (he : ∀ᶠ q in 𝓝 p, Z (j q) = mfderiv I J j q (Y q)) (u : TangentSpace I p) :
    hg.vectorDerivative Y p u =
      projection hg p (hh.vectorDerivative Z (j p) (mfderiv I J j p u)) := by
  obtain ⟨f, D, _, R, hD, P⟩ := chart hg hh hj p
  have ha := mem_extChartAt_source (I := I) p
  have hb := mem_extChartAt_source (I := J) (j p)
  have ht := (isOpen_extChartAt_target (I := I) p).mem_nhds (mem_extChartAt_target p)
  have hq : Tendsto (extChartAt I p).symm (𝓝 (extChartAt I p p)) (𝓝 p) := by
    simpa only [extChartAt_to_inv] using
      ((continuousOn_extChartAt_symm p).continuousAt ht).tendsto
  have he' : ∀ᶠ y in 𝓝 (extChartAt I p p),
      vectorEntry J (j p) Z (f y) = fderiv ℝ f y (vectorEntry I p Y y) := by
    filter_upwards [R.isOpen.mem_nhds R.mem, hq.eventually he] with y hy hy'
    obtain ⟨q, hq, rfl⟩ := (extChartAt I p).surjOn (hD hy)
    rw [(extChartAt I p).left_inv hq] at hy'
    rw [R.agrees _ hq hy, vectorEntry_apply (R.mapsTo _ hq hy), vectorEntry_apply hq,
      R.deriv hq hy ((hj q).mdifferentiableAt (by simp)), hy']
  have hz : DifferentiableWithinAt ℝ (vectorEntry J (j p) Z) (extChartAt J (j p)).target
      (f (extChartAt I p p)) := by
    rw [R.agrees _ ha R.mem]
    exact Current.vector_entry_diff hZ
  have H := P.vector_extension R.mem (side R hD)
    ((Current.vector_entry_diff hY).differentiableAt ht) hz he' (chartD I p p u)
  rw [R.deriv ha R.mem ((hj p).mdifferentiableAt (by simp)), R.agrees _ ha R.mem,
    vectorEntry_apply ha, vectorEntry_apply hb] at H
  apply (chartD_invertible I ha).injective
  rw [projection_entry R hg hh hj, Current.tangent_derivative_apply,
    Current.tangent_derivative_apply, fderivWithin_of_mem_nhds ht]
  exact H

end Curvature.Optical.InducedConnection
