import Curvature.Geometry.MetricTransport.Acceleration
import Curvature.Hypersurface.Definitions

/-!
# Intrinsic acceleration and affinely parametrized geodesics

Use the ambient connection along the curve with its own velocity. The
geodesic equation is the vanishing of this tangent vector. The chart
calculation applies equally to relative diffeomorphisms on the interiors.

See `st:fd029-1:transport`.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField J N} {Φ : M → N} {U : Set M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {γ : ℝ → M} {s : ℝ}

local notation "R" => 𝓘(ℝ,ℝ)

namespace SmoothMetric

variable (hg : SmoothMetric I g)

def curveAcceleration (γ : ℝ → M) (s : ℝ) : TangentSpace I (γ s) :=
  Hypersurface.derivativeAlong R I hg γ (fun t => mfderiv R I γ t (1 : ℝ)) s (1 : ℝ)

def IsGeodesicAt (γ : ℝ → M) (s : ℝ) : Prop := hg.curveAcceleration γ s = 0

theorem acceleration_preferred (hγ : ∀ᶠ r in 𝓝 s, ContMDiffAt R I 2 γ r) :
    chartD I (γ s) (γ s) (hg.curveAcceleration γ s) =
      acceleration (hg.representative (γ s)) (extChartAt I (γ s) ∘ γ) s := by
  let α := extChartAt I (γ s)
  let c := α ∘ γ
  let V := fun t => chartD I (γ s) (γ t) (mfderiv R I γ t (1 : ℝ))
  have hs := mem_extChartAt_source (I := I) (γ s)
  have he : V =ᶠ[𝓝 s] deriv c := by
    filter_upwards [hγ,hγ.self_of_nhds.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' hs)] with r hr hα
    rw [extChartAt_source] at hα
    have hd := mfderiv_comp r (mdifferentiableAt_extChartAt (I := I) hα)
      (hr.mdifferentiableAt (by norm_num))
    rw [mfderiv_eq_fderiv] at hd
    exact (DFunLike.congr_fun hd (1 : ℝ)).symm
  dsimp only [curveAcceleration,Hypersurface.derivativeAlong]
  rw [mfderiv_eq_fderiv]
  let L := chartD I (γ s) (γ s)
  change L (L.inverse (fderiv ℝ V s (1 : ℝ) +
    christoffel (hg.representative (γ s)) (c s) (V s) (V s))) = _
  rw [(show L.IsInvertible from chartD_invertible I hs).self_apply_inverse,
    he.fderiv_eq (𝕜 := ℝ),he.eq_of_nhds]
  rfl

theorem acceleration_inChart (ha : HasChartExtensions I I (id : M → M))
    {a : M} {G : E → Form E} {W : Set E} (A : MetricRepresentative I g a (γ s) G W)
    (hγ : ∀ᶠ r in 𝓝 s, ContMDiffAt R I 2 γ r) :
    chartD I a (γ s) (hg.curveAcceleration γ s) =
      acceleration G (extChartAt I a ∘ γ) s := by
  obtain ⟨V,B⟩ := hg.representative_spec (γ s)
  obtain ⟨f,D,C⟩ := ha (γ s) (γ s) a B.source A.source
  obtain ⟨_,hx,Q⟩ := C.metric_pullback B A mdifferentiable_id rfl
    (by intro z u v; rw [mfderiv_id]; rfl)
  let α := extChartAt I (γ s)
  let c := α ∘ γ
  have hc : ContDiffAt ℝ 2 c s := contMDiffAt_iff_contDiffAt.mp
    (contMDiffAt_extChartAt.comp s hγ.self_of_nhds)
  have he : f ∘ c =ᶠ[𝓝 s] extChartAt I a ∘ γ := by
    filter_upwards [hγ.self_of_nhds.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' B.source),hc.continuousAt.preimage_mem_nhds
      (C.isOpen.mem_nhds C.mem)] with t ht ht'
    exact C.agrees _ ht ht'
  have H := Q.acceleration_map (s := s) (c := c) hx hc
  rw [acceleration_congr he,← hg.acceleration_preferred hγ,show c s = extChartAt I (γ s) (γ s) from rfl,
    C.deriv B.source C.mem mdifferentiableAt_id,mfderiv_id] at H
  exact H

theorem geodesic_iff (ha : HasChartExtensions I I (id : M → M))
    {a : M} {G : E → Form E} {W : Set E} (A : MetricRepresentative I g a (γ s) G W)
    (hγ : ∀ᶠ r in 𝓝 s, ContMDiffAt R I 2 γ r) :
    hg.IsGeodesicAt γ s ↔ acceleration G (extChartAt I a ∘ γ) s = 0 := by
  rw [← hg.acceleration_inChart ha A hγ]
  exact (map_eq_zero_iff _ (chartD_invertible I A.source).injective).symm

end SmoothMetric

namespace MetricTransport

variable [FiniteDimensional ℝ F] [IsManifold J ∞ N]
    (P : MetricTransport I J g h Φ U) (hg : SmoothMetric I g) (hh : SmoothMetric J h)

include P

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
theorem curve_regular (hp : γ s ∈ U) (hγ : ∀ᶠ r in 𝓝 s, ContMDiffAt R I 2 γ r) :
    ∀ᶠ r in 𝓝 s, ContMDiffAt R J 2 (Φ ∘ γ) r := by
  filter_upwards [hγ,hγ.self_of_nhds.continuousAt.preimage_mem_nhds (P.isOpen.mem_nhds hp)]
    with r hr hU
  exact ((P.smooth.contMDiffAt (P.isOpen.mem_nhds hU)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp r hr

theorem acceleration (hp : γ s ∈ U) (hi : I.IsInteriorPoint (γ s))
    (hγ : ∀ᶠ r in 𝓝 s, ContMDiffAt R I 2 γ r) :
    mfderiv I J Φ (γ s) (hg.curveAcceleration γ s) = hh.curveAcceleration (Φ ∘ γ) s := by
  obtain ⟨W,V,A,_,_,Q⟩ := P.chart hg hh hp hi
  let α := extChartAt I (γ s)
  let β := extChartAt J (Φ (γ s))
  let c := α ∘ γ
  have hc : ContDiffAt ℝ 2 c s := contMDiffAt_iff_contDiffAt.mp
    (contMDiffAt_extChartAt.comp s hγ.self_of_nhds)
  have he : writtenInExtChartAt I J (γ s) Φ ∘ c =ᶠ[𝓝 s] β ∘ Φ ∘ γ := by
    filter_upwards [hγ.self_of_nhds.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' (mem_extChartAt_source (I := I) (γ s))),
      hc.continuousAt.preimage_mem_nhds (A.isOpen.mem_nhds A.mem)] with t ht ht'
    exact A.agrees _ ht ht'
  have H := Q.acceleration_map (s := s) (c := c) A.mem hc
  rw [acceleration_congr he,← hg.acceleration_preferred hγ,
    show c s = extChartAt I (γ s) (γ s) from rfl,
    A.deriv (mem_extChartAt_source _) A.mem (P.mdiff hp)] at H
  apply (chartD_invertible J (mem_extChartAt_source (Φ (γ s)))).injective
  exact H.trans (hh.acceleration_preferred (P.curve_regular hp hγ)).symm

theorem geodesic_iff (hp : γ s ∈ U) (hi : I.IsInteriorPoint (γ s))
    (hγ : ∀ᶠ r in 𝓝 s, ContMDiffAt R I 2 γ r) :
    hg.IsGeodesicAt γ s ↔ hh.IsGeodesicAt (Φ ∘ γ) s := by
  rw [SmoothMetric.IsGeodesicAt,SmoothMetric.IsGeodesicAt,← P.acceleration hg hh hp hi hγ]
  exact (map_eq_zero_iff _ (P.bijective hg hp).1).symm

end MetricTransport

namespace SmoothMetric

variable (hg : SmoothMetric I g)

/-- A smooth ambient coordinate germ at a face obeys the limiting
geodesic equation. The actual curve only needs to be smooth on
the interior, with this germ on the prescribed side. -/
theorem geodesic_at_face (ha : HasChartExtensions I I (id : M → M))
    {a : M} {G : E → Form E} {W : Set E} (A : MetricRepresentative I g a (γ s) G W)
    {D : Set ℝ} (hs : s ∈ D) (hs' : s ∈ closure (interior D))
    (hc : ContinuousWithinAt γ D s)
    (hγ : ContMDiffOn R I 2 γ (interior D))
    (hz : ∀ᶠ r in 𝓝[interior D] s, hg.IsGeodesicAt γ r)
    {c : ℝ → E} (he : c =ᶠ[𝓝[D] s] extChartAt I a ∘ γ) (hd : ContDiffAt ℝ 2 c s) :
    acceleration G c s = 0 := by
  have hu : c s ∈ W := by rw [he.eq_of_nhdsWithin hs]; exact A.mem
  apply acceleration_limit A.metric hu hd hs'
  have he' := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he)
  have hx : ∀ᶠ r in 𝓝[D] s, γ r ∈ (extChartAt I a).source :=
    hc.eventually (extChartAt_source_mem_nhds' A.source)
  filter_upwards [self_mem_nhdsWithin,hz,mem_nhdsWithin_of_mem_nhds he',
    hx.filter_mono (nhdsWithin_mono s interior_subset),mem_nhdsWithin_of_mem_nhds
      (hd.continuousAt.preimage_mem_nhds (A.metric.isOpen.mem_nhds hu))] with r hr hzero hEq hrx hrw
  have hcr : c =ᶠ[𝓝 r] extChartAt I a ∘ γ := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hr,hEq] with t ht ht'
    exact ht' ht
  have hmem : extChartAt I a (γ r) ∈ W := by
    rw [mem_preimage,hcr.eq_of_nhds] at hrw
    exact hrw
  have B : MetricRepresentative I g a (γ r) G W := ⟨hrx,hmem,A.metric,A.agrees⟩
  have hr' : ∀ᶠ t in 𝓝 r, ContMDiffAt R I 2 γ t :=
    (isOpen_interior.eventually_mem hr).mono
      fun _ ht => hγ.contMDiffAt (isOpen_interior.mem_nhds ht)
  rw [acceleration_congr hcr]
  exact (hg.geodesic_iff ha B hr').mp hzero

end SmoothMetric
end Curvature
