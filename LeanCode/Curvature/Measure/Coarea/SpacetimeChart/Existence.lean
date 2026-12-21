import Curvature.Measure.Coarea.SpacetimeChart.Basic

/-!
# Adapted spacetime coordinates across both caps

The chart construction in st:coarea:spacetime-chart works directly on
an ambient extension of the two labels. The inverse is then restricted
to precisely the original times.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)

local notation "S" => 𝓘(ℝ,V)

variable [IsManifold I ∞ M]

include h

theorem chart_extension (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (p : M) :
    ∃ (e : OpenPartialHomeomorph E E) (W : Set E),
      extChartAt I p p ∈ e.source ∧ e (extChartAt I p p) ∈ W ∧
      IsOpen W ∧ W ⊆ e.target ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      W ∩ e.symm ⁻¹' (extChartAt I p).target = W ∩ timeRow D ⁻¹' J.carrier ∧
      ∀ y ∈ (extChartAt I p).target, y ∈ e.source →
        (D (e y)).1 = (t ((extChartAt I p).symm y), u ((extChartAt I p).symm y)) := by
  let c := extChartAt I p
  let x := c p
  have hp := mem_extChartAt_source (I := I) p
  obtain ⟨f,U,Hf'⟩ := h.smooth_t p p hp
  obtain ⟨k,V',K⟩ := h.smooth_u p p hp
  let O := (U ∩ V') ∩ I.symm ⁻¹' (chartAt H p).target
  have ho : IsOpen O := (Hf'.isOpen.inter K.isOpen).inter
    ((chartAt H p).open_target.preimage I.continuous_symm)
  have hc : x ∈ c.target := mem_extChartAt_target _
  have hx : x ∈ O := by
    change x ∈ (extChartAt I p).target at hc
    rw [extChartAt_target] at hc
    exact ⟨⟨Hf'.mem,K.mem⟩,hc.1⟩
  let F (z) := (f z,k z)
  have hs : ContDiffOn ℝ ∞ F O :=
    (Hf'.smooth.mono (fun _ hz => hz.1.1)).prodMk (K.smooth.mono (fun _ hz => hz.1.2))
  have hd : Function.Surjective (fderiv ℝ F x) := by
    have Hf := (Hf'.smooth.contDiffAt (Hf'.isOpen.mem_nhds Hf'.mem)).differentiableAt (by simp)
    have Hk := (K.smooth.contDiffAt (K.isOpen.mem_nhds K.mem)).differentiableAt (by simp)
    intro w
    obtain ⟨v,hv⟩ := h.labels_surjective p w
    refine ⟨chartD I p p v,?_⟩
    rw [Hf'.deriv hp Hf'.mem,K.deriv hp K.mem] at hv
    have hF : fderiv ℝ F x = (fderiv ℝ f x).prod (fderiv ℝ k x) :=
      (Hf.hasFDerivAt.prodMk Hk.hasFDerivAt).fderiv
    rw [hF]
    exact hv
  obtain ⟨e,he,hsub,h₁,h₂,heq⟩ := local_coordinates D ho hx hs hd
  have hlabel (y) (hy : y ∈ c.target) (hy' : y ∈ e.source) :
      (D (e y)).1 = (t (c.symm y),u (c.symm y)) := by
    obtain ⟨q,hq,rfl⟩ := c.surjOn hy
    rw [heq,c.left_inv hq]
    exact Prod.ext (Hf'.agrees q hq (hsub hy').1.1) (K.agrees q hq (hsub hy').1.2)
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source he))
  let W := Metric.ball (e x) r
  have ht (z) (hz : z ∈ e.source) (hi : z ∈ Set.range I) : z ∈ c.target := by
    unfold c
    rw [extChartAt_target]
    exact ⟨(hsub hz).2,hi⟩
  have hside (z) (hz : z ∈ e.source) (hi : z ∈ Set.range I) :
      timeRow D (e z) ∈ J.carrier ∧ (timeRow D (e z) ∈ interior J.carrier ↔
        z ∈ interior (Set.range I)) := by
    have hz' := ht z hz hi
    have hc' := c.map_target hz'
    rw [show timeRow D (e z) = t (c.symm z) from congrArg Prod.fst (hlabel z hz' hz)]
    refine ⟨h.values _,?_⟩
    have hi' : c (c.symm z) ∈ interior c.target ↔ z ∈ interior (Set.range I) := by
      rw [c.right_inv hz']
      have hE := extChartAt_target_eventuallyEq_of_mem hz'
      exact ⟨hE.mem_interior,hE.symm.mem_interior⟩
    exact (h.interior _).symm.trans
      ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := I) (by simp : (∞ : ℕ∞ω) ≠ 0)
        (chart_mem_atlas H p) (by rwa [← extChartAt_source I] : c.symm z ∈
          (chartAt H p).source)).trans hi')
  have hopen : IsOpenMap (timeRow D) := isOpenMap_fst.comp (isOpenMap_fst.comp D.isOpenMap)
  have hfull := relative_image J (timeRow D) hopen I.isClosed_range
    (I.range_subset_closure_interior (extChartAt_target_subset_range p hc)) e he
    Metric.isOpen_ball (convex_ball (e x) r) (Metric.mem_ball_self hr) hB hside
  refine ⟨e,W,he,Metric.mem_ball_self hr,Metric.isOpen_ball,hB,h₁,h₂,?_,hlabel⟩
  rw [← hfull]
  exact Set.Subset.antisymm
    (fun z hz => ⟨hz.1,extChartAt_target_subset_range _ hz.2⟩)
    (fun z hz => ⟨hz.1,ht _ (e.map_target (hB hz.1)) hz.2⟩)

theorem adapted (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (p : M) :
    ∃ X : SpacetimeChart I J t u D, p ∈ X.target := by
  obtain ⟨e,W,he,hw,ho,ht,h₁,h₂,hfull,hlabel⟩ := h.chart_extension D p
  let c := extChartAt I p
  let Y := (e.symm.restrOpen W ho).toPartialEquiv.trans c.symm
  have hsource : Y.source = W ∩ timeRow D ⁻¹' J.carrier := by
    change (e.target ∩ W) ∩ e.symm ⁻¹' c.target = _
    rw [inter_eq_right.mpr ht]
    exact hfull
  have hs : ContMDiffOn I 𝓘(ℝ,E) ∞ c c.source := by
    unfold c
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have htgt : IsOpen Y.target :=
    hs.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source _) (e.symm.restrOpen W ho).open_target
  have hf : ContMDiffOn 𝓘(ℝ,E) I ∞ Y.toFun Y.source :=
    (contMDiffOn_extChartAt_symm _).comp (h₂.contMDiffOn.mono (fun _ hz => hz.1.1)) (fun _ hz => hz.2)
  have hg : ContMDiffOn I 𝓘(ℝ,E) ∞ Y.invFun Y.target :=
    h₁.contMDiffOn.comp (hs.mono (fun _ hz => hz.1)) (fun _ hz => hz.2.1)
  have hy (y) (hy : y ∈ Y.source) : (D y).1 = (t (Y.toFun y),u (Y.toFun y)) := by
    have H := hlabel (e.symm y) hy.2 (e.map_target hy.1.1)
    rw [e.right_inv hy.1.1] at H
    exact H
  exact ⟨⟨Y,W,ho,hsource,htgt,hf,hg, fun y hz => congrArg Prod.fst (hy y hz).symm,
    fun y hz => congrArg Prod.snd (hy y hz).symm⟩,mem_extChartAt_source p,he,hw⟩

end Curvature.Coarea.NullSetting
