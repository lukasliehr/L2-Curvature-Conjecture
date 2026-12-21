import Curvature.Registration.WaveHit.Basic
import Curvature.Registration.SegmentJet.Charts

/-!
# Smooth comparison from a continuous inverse on the common side

For `st:fd217-1:wave-hit`, the topological inverse is already fixed on
the actual image. Invert a smooth chart extension on an open set. Its
agreement with the continuous inverse follows by local injectivity,
also at a face. This argument works for the cut inclusion as well.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit

variable {E E' E'' H H' H'' M M' P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace P] [ChartedSpace H'' P]

structure Germ (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (f : M → M') (p : M) : Prop where
  cont : ContinuousAt f p
  ext : ∀ a b, p ∈ (extChartAt I a).source → f p ∈ (extChartAt J b).source →
    ∃ φ W, ChartRepresentative I J f a b p φ W

namespace Germ

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {K : ModelWithCorners ℝ E'' H''} {f : M → M'} {Y : M' → P} {Z : M → P} {p : M}

theorem of_smooth (h : ContMDiff I J ∞ f) (he : HasChartExtensions I J f) (p : M) :
    Germ I J f p := ⟨h.continuous.continuousAt,he p⟩

theorem comp (hY : Germ J K Y (f p)) (hf : Germ I J f p) : Germ I K (Y ∘ f) p := by
  refine ⟨hY.cont.comp hf.cont,fun a b ha hb => ?_⟩
  have hc := mem_extChartAt_source (I := J) (f p)
  obtain ⟨φ,W,H⟩ := hf.ext a (f p) ha hc
  obtain ⟨ψ,V,L⟩ := hY.ext (f p) b hc hb
  exact ⟨_,_,L.comp H ha⟩

variable [IsManifold I ∞ M] [IsManifold J ∞ M'] [IsManifold K ∞ P]

omit [IsManifold I ∞ M] [IsManifold J ∞ M'] in
theorem smooth (hf : Germ I J f p) : ContMDiffAt I J ∞ f p := by
  apply contMDiffAt_iff_target.mpr
  refine ⟨hf.cont,?_⟩
  obtain ⟨φ,U,H⟩ := hf.ext p (f p) (mem_extChartAt_source p) (mem_extChartAt_source _)
  have hc := (H.smooth.contDiffAt (H.isOpen.mem_nhds H.mem)).contMDiffAt
  apply (hc.comp p contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt (I := I) p).preimage_mem_nhds (H.isOpen.mem_nhds H.mem)] with z hz hU
  exact (H.agrees z hz hU).symm

omit [IsManifold I ∞ M] [IsManifold J ∞ M'] in
theorem diff (hf : Germ I J f p) : MDifferentiableAt I J f p :=
  hf.smooth.mdifferentiableAt (by simp)

variable [FiniteDimensional ℝ E']

omit [IsManifold I ∞ M] in
theorem lift (hc : ContinuousAt f p) (hY : Germ J K Y (f p))
    (hi : (mfderiv J K Y (f p)).IsInvertible) (hZ : Germ I K Z p)
    (he : Y ∘ f =ᶠ[𝓝 p] Z) : Germ I J f p := by
  refine ⟨hc,fun a b ha hb => ?_⟩
  have hy := mem_extChartAt_source (I := K) (Y (f p))
  obtain ⟨u,U,hu⟩ := hY.ext b (Y (f p)) hb hy
  obtain ⟨v,V,hv⟩ := hZ.ext a (Y (f p)) ha (he.eq_of_nhds ▸ hy)
  have hd : (fderiv ℝ u (extChartAt J b (f p))).IsInvertible := by
    have hu' := chartD_invertible J hb
    have hv' := chartD_invertible K hy
    have h : fderiv ℝ u (extChartAt J b (f p)) =
        (chartD K (Y (f p)) (Y (f p))).comp
          ((mfderiv J K Y (f p)).comp (chartD J b (f p)).inverse) := by
      ext1 w
      obtain ⟨w,rfl⟩ := hu'.surjective w
      rw [hu.deriv hb hu.mem hY.diff,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
        hu'.inverse_apply_self]
    rw [h]
    exact hv'.comp (hi.comp hu'.inverse)
  obtain ⟨L,hL⟩ := hd
  letI := FiniteDimensional.complete ℝ E'
  obtain ⟨e,heq,hm,hs,_,hi'⟩ := smoothLocalInverse hu.isOpen hu.mem hu.smooth (by simp) hL.symm
  have he' : v (extChartAt I a p) = e (extChartAt J b (f p)) := by
    rw [hv.agrees p ha hv.mem,heq,hu.agrees (f p) hb hu.mem,← he.eq_of_nhds]
    rfl
  have hh : ∀ᶠ z in 𝓝 p, f z ∈ (extChartAt J b).source ∧
      extChartAt J b (f z) ∈ e.source ∧ Y (f z) = Z z := by
    exact (hc.eventually (extChartAt_source_mem_nhds' hb)).and
      (((continuousAt_extChartAt' hb).comp hc).eventually
        (e.open_source.eventually_mem hm) |>.and he)
  obtain ⟨O,hO,ho,hp⟩ := mem_nhds_iff.mp hh
  obtain ⟨D,hD,hd',hw⟩ := chart_neighbourhood ha ho hp
  let A := (V ∩ v ⁻¹' e.target) ∩ D
  refine ⟨e.symm ∘ v,A,(hv.smooth.continuousOn.isOpen_inter_preimage hv.isOpen
    e.open_target).inter hD,⟨⟨hv.mem,by rw [mem_preimage,he']; exact e.map_source hm⟩,hd'⟩,
    hi'.comp (hv.smooth.mono (fun _ hx => hx.1.1)) (fun _ hx => hx.1.2),
    fun z hz hx => (hO (hw z hz hx.2)).1,fun z hz hx => ?_⟩
  obtain ⟨ha',hb',hc'⟩ := hO (hw z hz hx.2)
  rw [Function.comp_apply,hv.agrees z hz hx.1.1,← hc',← hu.agrees (f z) ha' (hs hb'),← heq,
    e.left_inv hb']

end Germ

end Curvature.Registration.WaveHit
