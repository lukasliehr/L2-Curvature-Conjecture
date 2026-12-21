import Curvature.Registration.HitTangency.Product

/-!
# Tangency at a maximum of a clock height

For Step 2 of `st:P0-match:causal:local`, the source level has height
zero in centred coordinates. The other graph is read using the target
clock after the isometry. The graph comparison is local and requires
the clock equation only on the indicated graph.
-/

open Filter Module Set IsManifold Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology Manifold

noncomputable section

namespace Curvature.Registration.HitTangency

open Harmonic (X)
open Temporal (Leaf)
open Sobolev (axis)
open Einstein (spacetime point)
open Curvature.Graph (MetricField directH directEquation maximal_tangency direct_maximal_iff)

local notation "Y" => Einstein.X
local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

private theorem ordered {G : MetricField} {O : Set Y} {f : X → ℝ}
    (hG : Chart.IsMetricOn G O) (ho : (0:Y) ∈ O) (ht : ∀ y ∈ O, G y (axis 0) (axis 0) < 0)
    (hf : ∀ᶠ x in 𝓝 (0:X), ContDiffAt ℝ ∞ f x)
    (he : f 0 = 0) (hn : ∀ x, f x ≤ 0)
    (h₁ : ∀ᶠ x in 𝓝 (0:X),
      (directH G x (f x) (fderiv ℝ f x)).PosDef ∧ directEquation G f x)
    (h₂ : ∀ᶠ x in 𝓝 (0:X),
      (directH G x 0 (fderiv ℝ (fun _ : X => (0:ℝ)) x)).PosDef ∧
        directEquation G (fun _ => 0) x) :
    ∀ᶠ x in 𝓝 (0:X), f x = 0 := by
  let z : X → ℝ := fun _ => 0
  have hm (u : X → ℝ) (hu : ContDiffAt ℝ ∞ u 0) (hu₀ : u 0 = 0) :
      ∀ᶠ x in 𝓝 (0:X), point (u x) x ∈ O := by
    have hz : graph u 0 = 0 := by
      rw [graph,hu₀]
      exact spacetime.map_zero
    exact (graph_smooth hu).continuousAt.eventually (hG.isOpen.eventually_mem (hz.symm ▸ ho))
  obtain ⟨Ω,hΩ,hopen,hz⟩ := mem_nhds_iff.mp
    (hf.and ((hm f hf.self_of_nhds he).and ((hm z contDiffAt_const rfl).and (h₁.and h₂))))
  have hs : ContDiffOn ℝ ∞ f Ω := fun _ hx => (hΩ hx).1.contDiffWithinAt
  have hm₁ := fun y hy => (hΩ (a := y) hy).2.1
  have hm₂ := fun y hy => (hΩ (a := y) hy).2.2.1
  have hp₁ := fun y hy => (hΩ (a := y) hy).2.2.2.1.1
  have hp₂ := fun y hy => (hΩ (a := y) hy).2.2.2.2.1
  refine maximal_tangency (g := z) hG hopen hz ht hs contDiffOn_const he
    (fun x _ => hn x) hm₁ hm₂ hp₁ hp₂ ?_ ?_
  · intro x hx
    exact (direct_maximal_iff hG hopen ht
      (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hm₁ hp₁ hx).mpr
      (hΩ hx).2.2.2.1.2
  · intro x hx
    exact (direct_maximal_iff hG hopen ht (f := z) contDiffOn_const hm₂ hp₂ hx).mpr
      (hΩ hx).2.2.2.2.2

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 4) M] [ChartedSpace (EuclideanHalfSpace 4) M']
    [IsManifold R ∞ M] [IsManifold R ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField R M} {g' : BilinearField R M'}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D R J g t ι F) (d' : Development D R J' g' t' ι' F')
    {e : OpenPartialHomeomorph M M'} {b s : ℝ} {x : D.M}

private theorem surface_near {G : MetricField} {O : Set Y} {Z : Y → M} {f : X → ℝ}
    (hd : d.Smooth) (P : MetricMap G O g Z) (ho : (0:Y) ∈ O)
    (hf : ∀ᶠ y in 𝓝 (0:X), ContDiffAt ℝ ∞ f y) (hf₀ : f 0 = 0)
    (hs : s ∈ J.carrier) (he : ∀ᶠ y in 𝓝 (0:X), t (Z (graph f y)) = s) :
    ∀ᶠ y in 𝓝 (0:X), (directH G y (f y) (fderiv ℝ f y)).PosDef ∧ directEquation G f y := by
  have hz : graph f 0 = 0 := by rw [graph,hf₀]; exact spacetime.map_zero
  have hc : ∀ᶠ y in 𝓝 (0:X), graph f y ∈ O :=
    (graph_smooth hf.self_of_nhds).continuousAt.eventually (P.model.isOpen.eventually_mem (hz.symm ▸ ho))
  filter_upwards [eventually_eventually_nhds.mpr hf,hc,eventually_eventually_nhds.mpr he]
    with y hy hm hh
  exact P.graph_equation d hd ⟨s,hs⟩ hy hm hh

/-- Coincidence is expressed on labels, so it can be used to prove
openness of the entire maximum set. -/
theorem contact (hd : d.Smooth) (hd' : d'.Smooth) (hJ : Icc (0:ℝ) b ⊆ J.carrier)
    (hs : s ∈ J'.carrier) {H : D.M → ℝ} (hh : ContMDiff S 𝓘(ℝ) ∞ H)
    (hr : H x ∈ Ioo 0 b) (hmax : ∀ y, H y ≤ H x)
    (he : IsometryOn R R g g' e.source e)
    (hw : ∀ᶠ y in 𝓝 x, F (H y,y) ∈ e.source ∧ t' (e (F (H y,y))) = s) :
    ∀ᶠ y in 𝓝 x, H y = H x := by
  let χ := chartAt X x
  have hx : x ∈ χ.source := mem_chart_source _ _
  have hχ : χ ∈ maximalAtlas S ∞ D.M := chart_mem_maximalAtlas x
  let Z := centered F χ (H x) (χ x)
  obtain ⟨G,O,hO,P,ht⟩ := product_patch d hd hJ hχ hx hr
  let W := O ∩ Z ⁻¹' e.source
  have ho : IsOpen W := P.smooth.continuousOn.isOpen_inter_preimage P.model.isOpen e.open_source
  have hz : (0:Y) ∈ W := by
    refine ⟨hO,?_⟩
    rw [mem_preimage,show Z 0 = _ from centered_zero F (H x) hx]
    exact hw.self_of_nhds.1
  have B : MetricMap G W g Z := P.restrict ho inter_subset_left
  have B' := B.compose he (fun _ hv => hv.2)
  let ψ := fun y : X => χ.symm (χ x + y)
  let f := fun y : X => H (ψ y) - H x
  have hu : ∀ᶠ y : X in 𝓝 0, χ x + y ∈ χ.target :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (χ.open_target.eventually_mem (by simpa using χ.map_source hx))
  have hψ : Tendsto ψ (𝓝 0) (𝓝 x) := by
    have h : Tendsto (fun y : X => χ x + y) (𝓝 0) (𝓝 (χ x)) := by
      simpa using (show ContinuousAt (fun y : X => χ x + y) 0 from
        (continuous_const.add continuous_id).continuousAt).tendsto
    simpa only [ψ,χ.left_inv hx] using! (χ.symm.continuousAt (χ.map_source hx)).tendsto.comp h
  have hf : ∀ᶠ y in 𝓝 (0:X), ContDiffAt ℝ ∞ f y := by
    filter_upwards [hu] with y hy
    have hmap : ContMDiffAt S S ∞ ψ y :=
      (contMDiffAt_symm_of_mem_maximalAtlas hχ hy).comp y
        (show ContMDiffAt S S ∞ (fun z : X => χ x + z) y from
          contMDiffAt_const.add contMDiffAt_id)
    exact (contMDiffAt_iff_contDiffAt.mp ((hh _).comp y hmap)).sub contDiffAt_const
  have hf₀ : f 0 = 0 := by simp [f,ψ,χ.left_inv hx]
  have hg : ∀ᶠ y in 𝓝 (0:X), t' ((e ∘ Z) (graph f y)) = s := by
    filter_upwards [hψ.eventually hw] with y hy
    unfold Z
    rw [Function.comp_apply,graph,centered_apply]
    have h : H x + f y = H (ψ y) := by unfold f; ring
    rw [h]
    exact hy.2
  have hbase (y : X) : t (Z (graph (fun _ => 0) y)) = H x := by
    unfold Z
    rw [graph,centered_apply,add_zero,d.product.level _ (hJ (Ioo_subset_Icc_self hr))]
  have hh' := ordered B.model hz (fun _ hy => ht _ hy.1) hf hf₀
    (fun y => sub_nonpos.mpr (hmax (ψ y))) (surface_near d' hd' B' hz hf hf₀ hs hg)
    (surface_near d hd B hz (f := fun _ => 0) (Eventually.of_forall fun _ => contDiffAt_const)
      rfl (hJ (Ioo_subset_Icc_self hr)) (Eventually.of_forall hbase))
  have hc : Tendsto (fun y => χ y - χ x) (𝓝 x) (𝓝 (0:X)) := by
    simpa using (χ.continuousAt hx).tendsto.sub_const (χ x)
  filter_upwards [hc.eventually hh',χ.open_source.eventually_mem hx] with y hy hm
  simpa only [f,ψ,add_sub_cancel,χ.left_inv hm,sub_eq_zero] using hy

end Curvature.Registration.HitTangency
