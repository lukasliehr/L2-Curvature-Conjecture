import Curvature.Measure.Coarea.SpacetimeChart.Patch

/-!
# Smooth hypersurfaces in the time half-space

The time-oriented relative charts of st:coarea:spacetime-chart give
an atlas on the full level subtype, with no choice on an empty level.
Smoothness into such a level is tested after the ambient inclusion.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {J : Time.Domain} {t u : M → ℝ} {s : ℝ} {D : E ≃L[ℝ] (ℝ × ℝ) × Plane}
    {p : Sheet u s}


structure SheetAtlas (I : ModelWithCorners ℝ E H) (J : Time.Domain) (t u : M → ℝ)
    (D : E ≃L[ℝ] (ℝ × ℝ) × Plane) (s : ℝ) where
  clock : Continuous t
  patch : ∀ p : Sheet u s, SheetPatch I J t D p

namespace SheetAtlas

variable (C : SheetAtlas I J t u D s)
local notation "R" => (𝓡∂ 3)

@[implicit_reducible] def charted : ChartedSpace SheetHalf (Sheet u s) where
  atlas := range fun a => (C.patch a).chart C.clock
  chartAt a := (C.patch a).chart C.clock
  mem_chart_source a := ⟨(C.patch a).mem,(C.patch a).axis.mem⟩
  chart_mem_atlas a := ⟨a,rfl⟩

theorem coordinates (a q : Sheet u s) : letI := C.charted
    q ∈ (extChartAt R a).source →
      extChartAt R a q = (C.patch a).into ((C.patch a).X.invFun q.val) := by
  letI := C.charted
  intro hq
  rw [extChartAt_source] at hq
  exact (C.patch a).forward_apply hq

theorem inverse_valid (a : Sheet u s) : letI := C.charted
    ∀ x ∈ (extChartAt R a).target, (C.patch a).out x ∈ (C.patch a).X.source ∧
      ((extChartAt R a).symm x).val = (C.patch a).X.toFun ((C.patch a).out x) := by
  letI := C.charted
  intro x hx
  obtain ⟨q,hq,rfl⟩ := (extChartAt R a).surjOn hx
  rw [(extChartAt R a).left_inv hq,C.coordinates a q hq]
  rw [extChartAt_source] at hq
  have H : q ∈ (C.patch a).source := hq
  rw [(C.patch a).out_inv H,(C.patch a).X.right_inv' H.1]
  exact ⟨(C.patch a).X.map_target' H.1,rfl⟩

theorem param_smooth (a : Sheet u s) : letI := C.charted
    ContMDiffOn 𝓘(ℝ,SheetModel) I ∞ (Subtype.val ∘ (extChartAt R a).symm)
      (extChartAt R a).target := by
  letI := C.charted
  have H := (C.patch a).X.parametrization.comp
    (C.patch a).out_smooth.contMDiff.contMDiffOn (fun x hx => (C.inverse_valid a x hx).1)
  exact H.congr fun x hx => (C.inverse_valid a x hx).2

theorem manifold : letI := C.charted
    IsManifold R ∞ (Sheet u s) := by
  letI := C.charted
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  let W := (R).symm ⁻¹' (((C.patch a).chart C.clock).symm ≫ₕ
    (C.patch b).chart C.clock).source ∩ range R
  have ht (x) (hx : x ∈ W) : x ∈ (extChartAt R a).target := by
    rw [extChartAt_target]
    exact ⟨hx.1.1,hx.2⟩
  have hb (x) (hx : x ∈ W) : (extChartAt R a).symm x ∈ (extChartAt R b).source := by
    rw [extChartAt_source]
    exact hx.1.2
  have htarget (x) (hx : x ∈ W) : ((extChartAt R a).symm x).val ∈ (C.patch b).X.target :=
    (show (extChartAt R a).symm x ∈ (C.patch b).source from hx.1.2).1
  have H := (C.patch b).into_smooth.contMDiff.comp_contMDiffOn
    ((C.patch b).X.coordinates.comp ((C.param_smooth a).mono ht) htarget)
  exact (contMDiffOn_iff_contDiffOn.mp H).congr fun x hx => C.coordinates b _ (hb x hx)

theorem inclusion : letI := C.charted
    ContMDiff R I ∞ (Subtype.val : Sheet u s → M) := by
  letI := C.charted
  letI := C.manifold
  intro a
  let e := extChartAt R a
  have H := (C.param_smooth a).comp
    (show ContMDiffOn R 𝓘(ℝ,SheetModel) ∞ e e.source by
      unfold e; rw [extChartAt_source]; exact contMDiffOn_extChartAt)
    e.mapsTo
  have he (x) (hx : x ∈ e.source) : (x : M) = (Subtype.val ∘ e.symm ∘ e) x :=
    congrArg Subtype.val (e.left_inv hx).symm
  exact (H.congr he).contMDiffAt (extChartAt_source_mem_nhds a)

theorem corestrict {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {A : ModelWithCorners ℝ F K} {W : Set N} {f : N → Sheet u s}
    (hf : ContMDiffOn A I ∞ (Subtype.val ∘ f) W) :
    letI := C.charted
    ContMDiffOn A R ∞ f W := by
  letI := C.charted
  letI := C.manifold
  have hc := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr hf.continuousOn
  intro x hx
  rw [contMDiffWithinAt_iff_target]
  refine ⟨hc x hx,?_⟩
  let a := f x
  have H := (C.patch a).X.coordinates.contMDiffAt
    ((C.patch a).X.target_open.mem_nhds (C.patch a).mem)
  apply ((C.patch a).into_smooth.contMDiff.contMDiffAt.comp_contMDiffWithinAt x
    (H.comp_contMDiffWithinAt x (hf x hx))).congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [(hc x hx).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := R) a)] with y hy
  exact C.coordinates a _ hy

theorem immersion [FiniteDimensional ℝ E] [IsManifold I ∞ M] : letI := C.charted
    ∀ a : Sheet u s, Function.Injective (mfderiv R I (Subtype.val : Sheet u s → M) a) := by
  letI := C.charted
  letI := C.manifold
  intro a
  let k := (C.patch a).into ∘ (C.patch a).X.invFun
  have he : extChartAt R a =ᶠ[𝓝 a] k ∘ Subtype.val := by
    filter_upwards [extChartAt_source_mem_nhds (I := R) a] with y hy using C.coordinates a _ hy
  have hd : MDifferentiableAt I 𝓘(ℝ,SheetModel) k a.val :=
    (((C.patch a).into_smooth.contMDiff.contMDiffAt).comp a.val
      ((C.patch a).X.coordinates.contMDiffAt
        ((C.patch a).X.target_open.mem_nhds (C.patch a).mem))).mdifferentiableAt (by simp)
  have hc := he.mfderiv_eq (I := R) (I' := 𝓘(ℝ,SheetModel))
  rw [mfderiv_comp _ hd (C.inclusion.mdifferentiable (by simp) _)] at hc
  intro v w heq
  apply (chartD_invertible R (mem_extChartAt_source a)).injective
  rw [chartD,hc]
  exact congrArg (mfderiv I 𝓘(ℝ,SheetModel) k a.val) heq

theorem boundary (a : Sheet u s) : letI := C.charted
    (R).IsBoundaryPoint a ↔ t a.val ∉ interior J.carrier := by
  letI := C.charted
  letI := C.manifold
  have ha := mem_extChartAt_source (I := R) a
  rw [ModelWithCorners.IsBoundaryPoint,frontier_range_modelWithCornersEuclideanHalfSpace,
    mem_setOf_eq]
  rw [eq_comm]
  rw [C.coordinates a a ha, SheetPatch.into_zero,(C.patch a).X.inv_time (C.patch a).mem]
  exact (C.patch a).axis.boundary

end SheetAtlas
end Curvature.Coarea
