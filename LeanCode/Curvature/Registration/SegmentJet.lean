import Curvature.Registration.SegmentJet.Charts

/-!
# First jets of local isometries along a segment from a boundary

Lemma 32.30 (`st:registration:common-vacuum:segment-jet`). Use straight
segments in a common source chart to prove equality on a neighbourhood
of any point of first-jet agreement. This argument uses convexity of
the model range and applies at boundary points too. The clopen argument
then works along any continuous curve, including a constant curve.
-/

open Filter Module Set Metric IsManifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

variable {E F H K M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace P] [ChartedSpace H M] [ChartedSpace K P]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField J P} {A A' : Set M} {f f' : M → P}
    {p : M} [IsManifold I 1 M] [IsManifold J 1 P]

private theorem equal_at_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {u v : X → Y} {D : Set X} {x : X} (hx : x ∈ closure D)
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (he : u =ᶠ[𝓝[D] x] v) :
    u x = v x := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique
    ((hu.continuousWithinAt (s := D)).tendsto.congr' he) hv.continuousWithinAt.tendsto

namespace IsometryOn

variable (hf : IsometryOn I J g h A f) (hf' : IsometryOn I J g h A' f')

include hf hf'

theorem closed_jet [T2Space P] (hp : p ∈ A) (hp' : p ∈ A')
    (hc : p ∈ closure {q | SameJet I J f f' q}) : SameJet I J f f' p := by
  have he : f p = f' p := equal_at_closure hc (hf.differentiable hp).continuousAt
    (hf'.differentiable hp').continuousAt (by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact hq.1)
  have hx := mem_extChartAt_source (I := I) p
  have hy := mem_extChartAt_source (I := J) (f p)
  obtain ⟨φ,W,R⟩ := hf.extensions p hp p (f p) hx hy
  obtain ⟨φ',W',R'⟩ := hf'.extensions p hp' p (f p) hx (he.symm ▸ hy)
  refine (sameJet_iff_chart R R' hx R.mem R'.mem (hf.differentiable hp)
    (hf'.differentiable hp')).mpr ⟨?_,?_⟩
  · rw [R.agrees _ hx R.mem,R'.agrees _ hx R'.mem,he]
  · have H := (R.smooth.fderiv_of_isOpen R.isOpen (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).continuousOn
    have H' := (R'.smooth.fderiv_of_isOpen R'.isOpen (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).continuousOn
    have ha := continuousAt_extChartAt (I := I) p
    have hc₁ := (H.continuousAt (R.isOpen.mem_nhds R.mem)).comp ha
    have hc₂ := (H'.continuousAt (R'.isOpen.mem_nhds R'.mem)).comp ha
    apply equal_at_closure hc hc₁ hc₂
    filter_upwards [self_mem_nhdsWithin,extChartAt_source_mem_nhdsWithin (I := I) p,
      mem_nhdsWithin_of_mem_nhds (hf.openSet.mem_nhds hp),
      mem_nhdsWithin_of_mem_nhds (hf'.openSet.mem_nhds hp'),
      mem_nhdsWithin_of_mem_nhds (ha.preimage_mem_nhds (R.isOpen.mem_nhds R.mem)),
      mem_nhdsWithin_of_mem_nhds (ha.preimage_mem_nhds (R'.isOpen.mem_nhds R'.mem))]
      with q hq hq' ha' hb' hw hw'
    exact ((sameJet_iff_chart R R' hq' hw hw' (hf.differentiable ha')
      (hf'.differentiable hb')).mp hq).2

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hg : SmoothMetric I g) (hh : SmoothMetric J h) (hd : finrank ℝ E = finrank ℝ F)
include hg hh hd

theorem germ (hp : p ∈ A) (hp' : p ∈ A') (he : SameJet I J f f' p) : f =ᶠ[𝓝 p] f' := by
  let X := extChartAt I p
  let Y := extChartAt J (f p)
  let x := X p
  obtain ⟨G,U,R⟩ := hg.local_extension p p (mem_extChartAt_source p)
  obtain ⟨H,V,S⟩ := hh.local_extension (f p) (f p) (mem_extChartAt_source _)
  have S' : MetricRepresentative J h (f p) (f' p) H V := by rwa [← he.1]
  obtain ⟨φ,D,B,hs,hb⟩ := hf.pullback hp hd R S
  obtain ⟨φ',D',B',hs',hb'⟩ := hf'.pullback hp' hd R S'
  obtain ⟨he₀,he₁⟩ := (sameJet_iff_chart B B' R.source B.mem B'.mem
    (hf.differentiable hp) (hf'.differentiable hp')).mp he
  let W := (X.target ∩ D) ∩ (X.target ∩ D')
  have hW : W ∈ 𝓝[range I] x := by
    have hx : X.target ∈ 𝓝[range I] x := extChartAt_target_mem_nhdsWithin _
    exact inter_mem (inter_mem hx (mem_nhdsWithin_of_mem_nhds (B.isOpen.mem_nhds B.mem)))
      (inter_mem hx (mem_nhdsWithin_of_mem_nhds (B'.isOpen.mem_nhds B'.mem)))
  obtain ⟨δ,hδ,hr⟩ := Metric.mem_nhdsWithin_iff.mp hW
  have hm : x ∈ ball x δ ∩ range I :=
    ⟨mem_ball_self hδ,extChartAt_target_subset_range p (X.map_source R.source)⟩
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt (I := I) p).preimage_mem_nhds (ball_mem_nhds x hδ)] with q hq hδ'
  have hq' : X q ∈ ball x δ ∩ range I :=
    ⟨hδ',extChartAt_target_subset_range p (X.map_source hq)⟩
  have hl (s) (hst : s ∈ Icc (0:ℝ) 1) : SegmentJet.line x (X q - x) s ∈ W :=
    hr (((convex_ball x δ).inter I.convex_range).add_smul_sub_mem hm hq' hst)
  have hv := (SegmentJet.equal_on_segment R.metric hb hb'
    (inter_subset_right.trans hs) (inter_subset_right.trans hs') hl he₀ he₁).1
  rw [add_sub_cancel] at hv
  have hhq := hr hq'
  apply Y.injOn (B.mapsTo q hq hhq.1.2) (B'.mapsTo q hq hhq.2.2)
  exact (B.agrees q hq hhq.1.2).symm.trans (hv.trans (B'.agrees q hq hhq.2.2))

end IsometryOn

/-- Two local isometries of equal-dimensional smooth metrics with
the same initial jet agree to first order along the full curve. -/
theorem segment_jet [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space P]
    (hg : SmoothMetric I g) (hh : SmoothMetric J h) (hd : finrank ℝ E = finrank ℝ F)
    (hf : IsometryOn I J g h A f) (hf' : IsometryOn I J g h A' f')
    {r : ℝ} (hr : 0 ≤ r) {c : ℝ → M} (hc : ContinuousOn c (Icc 0 r))
    (ha : MapsTo c (Icc 0 r) A) (ha' : MapsTo c (Icc 0 r) A')
    (he : SameJet I J f f' (c 0)) :
    ∀ s ∈ Icc 0 r, SameJet I J f f' (c s) := by
  let u := (Icc 0 r).restrict c
  have hu : Continuous u := hc.restrict
  let B := {q | SameJet I J f f' q}
  let D := u ⁻¹' B
  have ho : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    have hh' : f =ᶠ[𝓝 (u s)] f' :=
      hf.germ hf' hg hh hd (ha s.property) (ha' s.property) hs
    have hb : B ∈ 𝓝 (u s) :=
      (eventually_eventually_nhds.mpr hh').mono fun _ he' => sameJet_of_germ he'
    exact hu.continuousAt.preimage_mem_nhds hb
  have hclosed : IsClosed D := by
    apply isClosed_of_closure_subset
    intro s hs
    have hb : u s ∈ closure B :=
      closure_mono (image_preimage_subset u B)
        (image_closure_subset_closure_image hu (mem_image_of_mem u hs))
    exact hf.closed_jet hf' (ha s.property) (ha' s.property) hb
  haveI : PreconnectedSpace (Icc 0 r) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hd' := (show IsClopen D from ⟨hclosed,ho⟩).eq_univ ⟨⟨0,left_mem_Icc.mpr hr⟩,he⟩
  exact fun s hs => show (⟨s,hs⟩ : Icc 0 r) ∈ D from hd'.symm ▸ mem_univ _

end Curvature.Registration
