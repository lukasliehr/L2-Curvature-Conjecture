import Curvature.Geometry.ObserverScaling
import Curvature.Geometry.JetScaling
import Curvature.DivCurl.Vacuum.Basic

/-!
# Spacelike inclusions under a constant rescaling

For `st:fd008-1:second-form` and `st:sequence:scaling`, the ambient
model may have a face. Its chart extensions are those of convention C1.
The source is boundaryless and the normal takes values in the ambient
tangent spaces. The future cones are unchanged as sets of vectors.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature

open DivCurl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    {g : BilinearField J N} {r : ℝ}

private theorem scale_neg_iff (hr : 0 < r) (t : ℝ) :
    (r^2)⁻¹ * t < 0 ↔ t < 0 := by
  have hc : 0 < (r^2)⁻¹ := by positivity
  simpa only [mul_zero] using
    (show (r^2)⁻¹ * t < (r^2)⁻¹ * 0 ↔ t < 0 from mul_lt_mul_iff_right₀ hc)

/-- The old local reference fields specify exactly the same cones for
the scaled metric, even when their lengths change. -/
def DivCurl.TimeOrientation.rescale [IsManifold J ∞ N]
    (o : TimeOrientation J g) (hr : 0 < r) : TimeOrientation J ((r^2)⁻¹ • g) where
  future := o.future
  local_reference q := by
    obtain ⟨U,S,ho,hq,hs,h⟩ := o.local_reference q
    refine ⟨U,S,ho,hq,hs,fun z hz => ?_⟩
    exact ⟨(scale_neg_iff hr _).mpr (h z hz).1,fun v =>
      ((h z hz).2 v).trans (and_congr (scale_neg_iff hr _).symm (scale_neg_iff hr _).symm)⟩

theorem IsLorentzian.rescale [FiniteDimensional ℝ F] (hg : IsLorentzian J g) (hr : 0 < r) :
    IsLorentzian J ((r^2)⁻¹ • g) := by
  refine ⟨hg.toSmoothMetric.scale (by positivity),hg.dim,fun q => ?_⟩
  obtain ⟨b,hb⟩ := hg.frame q
  exact ⟨_,hb.rescale hr⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ N]

namespace Hypersurface
local notation "I" => 𝓘(ℝ, E)

/-- The embedding and its induced metric, with a choice of smooth
future unit normal. Positivity implies injectivity of the differential. -/
structure Spacelike (g : BilinearField J N) (j : M → N)
    (T : ∀ p : M, TangentSpace J (j p)) (o : TimeOrientation J g) : Prop where
  spatial_dim : finrank ℝ E = 3
  ambient_dim : finrank ℝ F = 4
  atlas : HasChartExtensions J J (id : N → N)
  ambient : IsLorentzian J g
  embedding : Topology.IsEmbedding j
  smooth : ContMDiff I J ∞ j
  positive : ∀ p v, v ≠ 0 → 0 < inducedField I J j g p v v
  normal_smooth : ∀ a : N, ContMDiffOn I 𝓘(ℝ, F) ∞
    (fun p => chartD J a (j p) (T p)) (j ⁻¹' (extChartAt J a).source)
  unit : ∀ p, g (j p) (T p) (T p) = -1
  normal : ∀ p u, g (j p) (T p) (mfderiv I J j p u) = 0
  future : ∀ p, o.future (j p) (T p)

namespace Spacelike

variable {j : M → N} {T : ∀ p : M, TangentSpace J (j p)} {o : TimeOrientation J g}
    (h : Spacelike (E := E) g j T o)

def k : BilinearField I M := secondForm I J h.ambient.toSmoothMetric j T

theorem k_apply (p : M) (u v : TangentSpace I p) :
    h.k p u v = -g (j p) (derivativeAlong I J h.ambient.toSmoothMetric j T p u)
      (mfderiv I J j p v) :=
  secondForm_apply I J h.ambient.toSmoothMetric j T p u v

include h

theorem spatial [IsManifold I ∞ M] : IsRiemannian I (inducedField I J j g) := by
  refine ⟨smooth_inducedField h.ambient.toSmoothMetric (h.smooth.mdifferentiable (by simp))
    (chartExtensions_of_smooth h.smooth) ?_, h.positive⟩
  intro p v w he
  by_contra hvw
  have hp := h.positive p (v - w) (sub_ne_zero.mpr hvw)
  rw [map_sub (inducedField I J j g p), he, sub_self, zero_apply] at hp
  exact lt_irrefl _ hp

theorem immersion (p : M) : Function.Injective (mfderiv I J j p) := by
  intro u v he
  by_contra huv
  have hp := h.positive p (u - v) (sub_ne_zero.mpr huv)
  rw [inducedField_apply,map_sub,he,sub_self,map_zero] at hp
  exact lt_irrefl _ hp

omit h in
theorem induced_scale (_h : Spacelike (E := E) g j T o) (_hr : 0 < r) :
    inducedField I J j ((r^2)⁻¹ • g) = (r^2)⁻¹ • inducedField I J j g := by
  funext p
  ext u v
  rfl

theorem rescale (hr : 0 < r) :
    Spacelike (E := E) ((r^2)⁻¹ • g) j (r • T) (o.rescale hr) := by
  refine ⟨h.spatial_dim,h.ambient_dim,h.atlas,h.ambient.rescale hr,h.embedding,h.smooth,
    fun p v hv => mul_pos (by positivity) (h.positive p v hv),?_,?_,?_,?_⟩
  · intro a
    simp only [Pi.smul_apply,map_smul]
    let L := r • ContinuousLinearMap.id ℝ F
    exact L.contDiff.contMDiff.comp_contMDiffOn (h.normal_smooth a)
  · exact fun p => IsLorentzian.scaled_unit_on_fibre hr (h.unit p) (fun _ _ => rfl)
  · intro p v
    change (r^2)⁻¹ * g (j p) (r • T p) (mfderiv I J j p v) = 0
    rw [map_smul,smul_apply,h.normal,smul_zero,mul_zero]
  · intro p
    obtain ⟨_,S,_,hp,_,hs⟩ := o.local_reference (j p)
    have ht := hs _ hp
    have hh := Observer.scaled_future (g := (g (j p)).toBilinForm) hr (h.unit p)
      ht.1 ((ht.2 _).mp (h.future p)).2
    apply (ht.2 _).mpr
    exact ⟨(scale_neg_iff hr _).mp (hh.1.trans_lt (by norm_num)),
      (scale_neg_iff hr _).mp hh.2.2.2⟩

end Spacelike
end Hypersurface
end Curvature
