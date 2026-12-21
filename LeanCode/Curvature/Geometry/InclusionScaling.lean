import Curvature.Geometry.InclusionScaling.Second
import Curvature.Geometry.InclusionScaling.Regular

/-!
# Rescaling a spacelike inclusion

Lemma 8.13 (`st:fd008-1:second-form`). The metric and orientation change
on the same ambient fibres. The normal is uniquely determined by the
orthogonality, unit and future conditions. The second form has the
sign prescribed for a timelike normal.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Hypersurface.Spacelike

open DivCurl

section Inclusion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} {r : ℝ} (h : Spacelike (E := E) g j T o)

local notation "I" => 𝓘(ℝ, E)
include h

/-- The tangent image and the prescribed unit normal span the full
ambient tangent space also at a point of the boundary. -/
theorem decompose (p : M) (W : TangentSpace J (j p)) :
    ∃ (u : TangentSpace I p) (z : ℝ), mfderiv I J j p u + z • T p = W := by
  letI := tangent_finite I p
  letI := tangent_finite J (j p)
  let L := (mfderiv I J j p).toLinearMap.coprod (LinearMap.toSpanSingleton ℝ _ (T p))
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨u,z⟩ hz
    change mfderiv I J j p u + z • T p = 0 at hz
    have hc := congrArg (g (j p) (T p)) hz
    rw [map_add,h.normal,map_smul,h.unit,smul_eq_mul,map_zero] at hc
    have he : z = 0 := by linarith
    rw [he,zero_smul,add_zero] at hz
    exact Prod.ext (h.immersion p (hz.trans (map_zero _).symm)) he
  have hd : finrank ℝ (TangentSpace I p × ℝ) = finrank ℝ (TangentSpace J (j p)) := by
    rw [finrank_prod,tangent_finrank,tangent_finrank,h.spatial_dim,h.ambient_dim,finrank_self]
  obtain ⟨⟨u,z⟩,he⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L) hd).mp hi W
  exact ⟨u,z,he⟩

theorem normal_unique (p : M) (W : TangentSpace J (j p)) (hu : g (j p) W W = -1)
    (hn : ∀ v, g (j p) W (mfderiv I J j p v) = 0) (hf : o.future (j p) W) : W = T p := by
  obtain ⟨u,z,rfl⟩ := h.decompose p W
  have hz : u = 0 := by
    by_contra hne
    have hpos := h.positive p u hne
    have he := hn u
    rw [map_add,add_apply,map_smul,smul_apply,h.normal,smul_zero,add_zero] at he
    exact hpos.ne' he
  subst u
  simp only [map_zero,zero_add] at hu hf ⊢
  rw [map_smul (g (j p)),smul_apply,map_smul,h.unit,smul_eq_mul,smul_eq_mul] at hu
  have hz : z = 1 ∨ z = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    nlinarith
  rcases hz with rfl | rfl
  · rw [one_smul]
  · obtain ⟨_,S,_,hp,_,hs⟩ := o.local_reference (j p)
    have h₀ := ((hs _ hp).2 _).mp (h.future p) |>.2
    have h₁ := ((hs _ hp).2 _).mp hf |>.2
    rw [neg_one_smul,map_neg,neg_apply] at h₁
    linarith

/-- The same orientation selects rT uniquely. All three identities
use the scaled ambient metric and the original embedding. -/
theorem inclusion_scaling (hr : 0 < r) :
    Spacelike (E := E) ((r^2)⁻¹ • g) j (r • T) (o.rescale hr) ∧
    inducedField I J j ((r^2)⁻¹ • g) = (r^2)⁻¹ • inducedField I J j g ∧
    (∀ p : M, ∀ W : TangentSpace J (j p),
      ((r^2)⁻¹ • g) (j p) W W = -1 →
      (∀ v, ((r^2)⁻¹ • g) (j p) W (mfderiv I J j p v) = 0) →
      (o.rescale hr).future (j p) W → W = r • T p) ∧
    (h.rescale hr).k = r⁻¹ • h.k :=
  ⟨h.rescale hr,h.induced_scale hr,(h.rescale hr).normal_unique,h.second_scale hr⟩

end Inclusion

section HalfSpace

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Ambient" => EuclideanSpace ℝ (Fin 4)
local notation "I" => 𝓡 3
local notation "J" => 𝓡∂ 4

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [MeasurableSpace N]
    [ChartedSpace Space M] [ChartedSpace (EuclideanHalfSpace 4) N]
    [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡∂ 4) ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} {r : ℝ}

/-- The half-space application takes its extension data directly from
C1. No boundaryless ambient chart is assumed at an included point. -/
theorem half_space (hc : Coarea.SmoothModel J N) (hg : IsLorentzian J g)
    (hj : Topology.IsEmbedding j) (hs : ContMDiff I J ∞ j)
    (hp : ∀ p v, v ≠ 0 → 0 < inducedField I J j g p v v)
    (ht : ∀ a : N, ContMDiffOn I 𝓘(ℝ, Ambient) ∞
      (fun p => chartD J a (j p) (T p)) (j ⁻¹' (extChartAt J a).source))
    (hu : ∀ p, g (j p) (T p) (T p) = -1)
    (hn : ∀ p v, g (j p) (T p) (mfderiv I J j p v) = 0)
    (hf : ∀ p, o.future (j p) (T p)) (hr : 0 < r) :
    IsRiemannian I (inducedField I J j g) ∧
    Spacelike (E := Space) ((r^2)⁻¹ • g) j (r • T) (o.rescale hr) ∧
    inducedField I J j ((r^2)⁻¹ • g) = (r^2)⁻¹ • inducedField I J j g ∧
    secondForm I J (hg.rescale hr).toSmoothMetric j (r • T) =
      r⁻¹ • secondForm I J hg.toSmoothMetric j T := by
  have h : Spacelike (E := Space) g j T o :=
    ⟨finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,hc.2.2.2.2.2,hg,hj,hs,hp,ht,hu,hn,hf⟩
  exact ⟨h.spatial,h.rescale hr,h.induced_scale hr,h.second_scale hr⟩

end HalfSpace
end Curvature.Hypersurface.Spacelike
