import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Measure.Coarea

/-!
# Gluing metrics on an existing open cover

For `st:fm203-1:glue-charts`, the local fields are only tested on
their own patches. Smooth representatives are shrunk in the model
space. This also applies at a face of a capped manifold. On a
boundaryless patch, the metric may be supplied by a smooth coordinate
pullback.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.WaveAtlas.GlueCharts

variable {E H S ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace S] {I : ModelWithCorners ℝ E H}

omit [TopologicalSpace S] in
theorem sections {V : S → Type*} (U : ι → Set S) (hc : ∀ p : S, ∃ i, p ∈ U i)
    (F : ι → ∀ p, V p) (he : ∀ i j p, p ∈ U i → p ∈ U j → F i p = F j p) :
    ∃! G : ∀ p, V p, ∀ i p, p ∈ U i → G p = F i p := by
  choose i hi using hc
  exact ⟨fun p => F (i p) p,fun j p hp => he _ _ _ (hi p) hp,fun _ h =>
    funext fun p => h (i p) p (hi p)⟩

section
variable [ChartedSpace H S]

theorem chart_neighborhood {p a : S} {U : Set S} (ho : IsOpen U) (hp : p ∈ U)
    (ha : p ∈ (extChartAt I a).source) :
    ∃ V : Set E, IsOpen V ∧ extChartAt I a p ∈ V ∧
      ∀ y ∈ (extChartAt I a).target ∩ V, (extChartAt I a).symm y ∈ U := by
  let e := extChartAt I a
  have hc : ContinuousWithinAt e.symm e.target (e p) :=
    continuousOn_extChartAt_symm _ _ (e.map_source ha)
  have he : ∀ᶠ z in 𝓝[e.target] e p, e.symm z ∈ U :=
    hc.eventually (ho.eventually_mem (by rwa [e.left_inv ha]))
  obtain ⟨V,hV,hv,hpV⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  exact ⟨V,hv,hpV,fun _ hx => hV hx.2 hx.1⟩

variable [FiniteDimensional ℝ E]

theorem metric_entries {U : Set S} {g h : BilinearField I S} {p a : S}
    (ho : IsOpen U) (hp : p ∈ U) (ha : p ∈ (extChartAt I a).source)
    (he : ∀ x ∈ U, g x = h x)
    (hh : HasSmoothEntriesAt I (finBasis ℝ E) h a p) :
    HasSmoothEntriesAt I (finBasis ℝ E) g a p := by
  obtain ⟨V,hV,hv,ht⟩ := chart_neighborhood ho hp ha
  intro i j
  obtain ⟨W,F,hW,hw,hF,h⟩ := hh i j
  refine ⟨V ∩ W,F,hV.inter hW,⟨hv,hw⟩,hF.mono inter_subset_right,fun y hy => ?_⟩
  refine (h ⟨hy.1,hy.2.2⟩).trans ?_
  dsimp only [chartMetric]
  rw [he _ (ht y ⟨hy.1,hy.2.1⟩)]

theorem lorentzian (hd : 2 ≤ finrank ℝ E)
    (U : ι → Set S) (ho : ∀ i, IsOpen (U i)) (hc : ∀ p, ∃ i, p ∈ U i)
    (g : ι → BilinearField I S)
    (he : ∀ i j p, p ∈ U i → p ∈ U j → g i p = g j p)
    (hs : ∀ i p, p ∈ U i → ∀ u v, g i p u v = g i p v u)
    (hn : ∀ i p, p ∈ U i → Function.Injective (g i p))
    (hr : ∀ i p, p ∈ U i → ∀ a, p ∈ (extChartAt I a).source →
      HasSmoothEntriesAt I (finBasis ℝ E) (g i) a p)
    (hf : ∀ i p, p ∈ U i → ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p),
      Observer.LorentzFrame (g i p).toBilinForm b ⟨0, by omega⟩) :
    ∃! G : BilinearField I S, IsLorentzian I G ∧ ∀ i p, p ∈ U i → G p = g i p := by
  obtain ⟨G,hG,huniq⟩ := sections U hc g he
  refine ⟨G,⟨⟨⟨?_,?_,?_⟩,hd,?_⟩,hG⟩,fun _ h => huniq _ h.2⟩
  · intro p
    obtain ⟨i,hi⟩ := hc p
    rw [hG i p hi]
    exact hs i p hi
  · intro p
    obtain ⟨i,hi⟩ := hc p
    rw [hG i p hi]
    exact hn i p hi
  · intro p a ha
    obtain ⟨i,hi⟩ := hc p
    exact metric_entries (ho i) hi ha (hG i) (hr i p hi a ha)
  · intro p
    obtain ⟨i,hi⟩ := hc p
    rw [hG i p hi]
    exact hf i p hi

end

section Pullback
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ E] [ChartedSpace E S] [IsManifold 𝓘(ℝ,E) ∞ S]
local notation "A" => 𝓘(ℝ,E)
local notation "B" => 𝓘(ℝ,V)

theorem pullback_entries {F : S → V} {G : V → Chart.Form V}
    {U : Set S} {O : Set V} {g : BilinearField A S}
    (ho : IsOpen U) (_hv : IsOpen O) (hf : ContMDiffOn A B ∞ F U)
    (hG : ContDiffOn ℝ ∞ G O) (ht : MapsTo F U O)
    (he : ∀ p ∈ U, ∀ u v, g p u v =
      G (F p) (mfderiv A B F p u) (mfderiv A B F p v)) :
    ∀ p ∈ U, ∀ a, p ∈ (extChartAt A a).source →
      HasSmoothEntriesAt A (finBasis ℝ E) g a p := by
  intro p hp a ha i j
  rw [extChartAt_source] at ha
  let e := chartAt E a
  let W := e.target ∩ e.symm ⁻¹' U
  have hW : IsOpen W := e.isOpen_inter_preimage_symm ho
  have hm : extChartAt A a p ∈ W := ⟨e.map_source ha,by
    change e.symm (e p) ∈ U
    rwa [e.left_inv ha]⟩
  have hx : e ∈ maximalAtlas A ∞ S := chart_mem_maximalAtlas _
  have gF : ContDiffOn ℝ ∞ (F ∘ e.symm) W :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hx).mono inter_subset_left) inter_subset_right)
  have hd := gF.fderiv_of_isOpen hW (m := ∞) (by simp)
  have hg := hG.comp gF (fun _ hy => ht hy.2)
  refine ⟨W,_,hW,hm,(hg.clm_apply (hd.clm_apply (contDiffOn_const (c := finBasis ℝ E i)))).clm_apply
    (hd.clm_apply (contDiffOn_const (c := finBasis ℝ E j))),fun y hy => ?_⟩
  have hy' : e.symm y ∈ U := hy.2.2
  have hc := mfderiv_comp y ((hf.contMDiffAt (ho.mem_nhds hy')).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas hx hy.2.1).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hc
  dsimp only [Function.comp_apply]
  rw [chartMetric_eq_coefficients g a hy.2.1]
  rw [hc]
  exact (he _ hy' _ _).symm

end Pullback
end Curvature.WaveAtlas.GlueCharts
