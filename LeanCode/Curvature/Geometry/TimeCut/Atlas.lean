import Curvature.Geometry.TimeCut.Chart

/-!
# Smooth cut atlas and local extensions

For `st:finite-P1:cauchy-restriction`, both directions of the change
between an ambient chart and a cut chart have smooth local extensions
from the retained side. Their compositions give open representatives
of the transition functions of the cut atlas.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain}

abbrev Family (I : ModelWithCorners ℝ E H) (J : Time.Domain) (t : M → ℝ) (K : Time.Domain) :=
  ∀ p : Cut t K, Patch I J t K p

namespace Family
variable (P : Family I J t K)

local notation "R" => (𝓡∂ 4)

@[implicit_reducible] def charts : ChartedSpace Half (Cut t K) where
  atlas := range fun a => (P a).chart
  chartAt a := (P a).chart
  mem_chart_source a := (P a).mem_source
  chart_mem_atlas a := ⟨a,rfl⟩

theorem coordinate (a z : Cut t K) : letI := P.charts
    z ∈ (extChartAt R a).source → extChartAt R a z = (P a).into ((P a).flat.e z.val) := by
  letI := P.charts
  intro hz
  rw [extChartAt_source] at hz
  exact (P a).forward_apply hz

theorem forward : letI := P.charts
    ∀ (p a : Cut t K) (b : M), p ∈ (extChartAt R a).source → p.val ∈ (extChartAt I b).source →
      ∃ (f : E → Model) (U : Set E), IsOpen U ∧ extChartAt I b p.val ∈ U ∧
        ContDiffOn ℝ ∞ f U ∧ ∀ z : Cut t K, z.val ∈ (extChartAt I b).source →
          extChartAt I b z.val ∈ U → z ∈ (extChartAt R a).source ∧
            f (extChartAt I b z.val) = extChartAt R a z := by
  letI := P.charts
  intro p a b hp hb
  rw [extChartAt_source] at hp
  change p ∈ (P a).source at hp
  let c := (P a).flat
  obtain ⟨f,U,ho,hm,hf,he⟩ := c.forward p.val hp.1 b hb
  have hw : IsOpen (U ∩ f ⁻¹' (P a).V) :=
    hf.continuousOn.isOpen_inter_preimage ho (P a).isOpen
  refine ⟨(P a).into ∘ f,U ∩ f ⁻¹' (P a).V,hw,⟨hm,?_⟩,
    (P a).into_smooth.comp_contDiffOn (hf.mono inter_subset_left),?_⟩
  · rw [mem_preimage,(he _ hb hm).2]
    exact hp.2
  · intro z hz hU
    obtain ⟨h₁,h₂⟩ := he _ hz hU.1
    have hV : c.e z.val ∈ (P a).V := h₂ ▸ (show f (extChartAt I b z.val) ∈ (P a).V from hU.2)
    have ha : z ∈ (extChartAt R a).source := by
      rw [extChartAt_source]
      exact ⟨h₁,hV⟩
    exact ⟨ha,by rw [Function.comp_apply,h₂,P.coordinate a z ha]⟩

theorem extensions : letI := P.charts
    HasChartExtensions R I (Subtype.val : Cut t K → M) := by
  letI := P.charts
  intro p a b hp hb
  have hp' : p ∈ (P a).source := by rwa [extChartAt_source] at hp
  let c := (P a).flat
  obtain ⟨f,U,ho,hm,hf,he⟩ := c.inverse p.val hp'.1 b hb
  have huv (z : Cut t K) (hz : z ∈ (extChartAt R a).source)
      (hU : extChartAt R a z ∈ (P a).out ⁻¹' U) :
      z.val ∈ (extChartAt I b).source ∧
        (f ∘ (P a).out) (extChartAt R a z) = extChartAt I b z.val := by
    rw [mem_preimage,P.coordinate a z hz,(P a).out_into] at hU
    rw [Function.comp_apply,P.coordinate a z hz,(P a).out_into]
    rw [extChartAt_source] at hz
    have hc : z.val ∈ c.e.source := (show z ∈ (P a).source from hz).1
    have h := he _ (c.e.map_source hc) hU
    rwa [c.e.left_inv hc] at h
  refine ⟨f ∘ (P a).out,(P a).out ⁻¹' U,ho.preimage (P a).out_smooth.continuous,?_,
    hf.comp (P a).out_smooth.contDiffOn (mapsTo_preimage _ _),
    fun z hz hu => (huv z hz hu).1,fun z hz hu => (huv z hz hu).2⟩
  rw [mem_preimage,P.coordinate a p hp,(P a).out_into]
  exact hm

theorem transitions : letI := P.charts
    HasChartExtensions R R (id : Cut t K → Cut t K) := by
  letI := P.charts
  intro p a b hp hb
  have h₀ := mem_extChartAt_source (I := I) p.val
  obtain ⟨f,U,F⟩ := P.extensions p a p.val hp h₀
  obtain ⟨g,V,ho,hm,hg,he⟩ := P.forward p b p.val hb h₀
  have hw : IsOpen (U ∩ f ⁻¹' V) := F.smooth.continuousOn.isOpen_inter_preimage F.isOpen ho
  have ht (z) (hz : z ∈ (extChartAt R a).source) (hu : extChartAt R a z ∈ U ∩ f ⁻¹' V) :
      z ∈ (extChartAt R b).source ∧ (g ∘ f) (extChartAt R a z) = extChartAt R b z := by
    have huv := hu.2
    rw [mem_preimage,F.agrees z hz hu.1] at huv
    rw [Function.comp_apply,F.agrees z hz hu.1]
    exact he z (F.mapsTo z hz hu.1) huv
  refine ⟨g ∘ f,U ∩ f ⁻¹' V,hw,⟨F.mem,?_⟩,hg.comp (F.smooth.mono inter_subset_left) inter_subset_right,
    fun z hz hu => (ht z hz hu).1,fun z hz hu => (ht z hz hu).2⟩
  rw [mem_preimage,F.agrees p hp F.mem]
  exact hm

theorem manifold : letI := P.charts
    IsManifold R ∞ (Cut t K) := by
  letI := P.charts
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  let D := (R).symm ⁻¹' ((P a).chart.symm ≫ₕ (P b).chart).source ∩ range R
  have ht (y) (hy : y ∈ D) : y ∈ (extChartAt R a).target := by
    rw [extChartAt_target]
    exact ⟨hy.1.1,hy.2⟩
  intro y hy
  let q := (extChartAt R a).symm y
  have ha : q ∈ (extChartAt R a).source := (extChartAt R a).map_target (ht y hy)
  have hb : q ∈ (extChartAt R b).source := by
    rw [extChartAt_source]
    exact hy.1.2
  obtain ⟨f,W,F⟩ := P.transitions q a b ha hb
  have hm : y ∈ W := by
    have h := F.mem
    rwa [show extChartAt R a q = y from (extChartAt R a).right_inv (ht y hy)] at h
  apply (F.smooth.contDiffAt (F.isOpen.mem_nhds hm)).contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hy
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (F.isOpen.mem_nhds hm)] with x hx hW
  have hx' := ht x hx
  have he := (extChartAt R a).right_inv hx'
  have he' := F.agrees _ ((extChartAt R a).map_target hx') (he.symm ▸ hW)
  rw [he] at he'
  exact he'.symm

end Family
end Curvature.TimeCut
