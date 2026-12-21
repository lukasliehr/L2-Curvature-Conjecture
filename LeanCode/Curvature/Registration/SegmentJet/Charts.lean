import Curvature.Registration.SegmentJet.Equation

/-!
# Comparing charts for local isometries

For `st:registration:common-vacuum:segment-jet`, shrink the ambient
representative so that every point on the source side lies in the
isometry domain. On this set the differential and the Christoffel
transport formula apply to all model vectors.
-/

open Filter Module Set IsManifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Chart

variable {E F H K M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace P] [ChartedSpace H M] [ChartedSpace K P]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField J P} {A A' : Set M} {f f' : M → P}
    {a p z : M} {b : P} {φ φ' : E → F} {W W' : Set E}

theorem chart_neighbourhood (ha : p ∈ (extChartAt I a).source) (ho : IsOpen A) (hp : p ∈ A) :
    ∃ U : Set E, IsOpen U ∧ extChartAt I a p ∈ U ∧
      ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ U → z ∈ A := by
  let X := extChartAt I a
  have hu := (continuousOn_extChartAt_symm a (X p) (X.map_source ha)).preimage_mem_nhdsWithin
    (ho.mem_nhds (show X.symm (X p) ∈ A by rwa [X.left_inv ha]))
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  obtain ⟨V,hv,hvo,hm⟩ := mem_nhds_iff.mp hU
  refine ⟨V,hvo,hm,fun z hz hV => ?_⟩
  have hh : X.symm (X z) ∈ A := hsub ⟨hv hV,X.map_source hz⟩
  rwa [X.left_inv hz] at hh

variable [IsManifold I 1 M] [IsManifold J 1 P]

theorem sameJet_iff_chart (R : ChartRepresentative I J f a b p φ W)
    (R' : ChartRepresentative I J f' a b p φ' W') (hz : z ∈ (extChartAt I a).source)
    (hw : extChartAt I a z ∈ W) (hw' : extChartAt I a z ∈ W')
    (hf : MDifferentiableAt I J f z) (hf' : MDifferentiableAt I J f' z) :
    SameJet I J f f' z ↔
      φ (extChartAt I a z) = φ' (extChartAt I a z) ∧
      fderiv ℝ φ (extChartAt I a z) = fderiv ℝ φ' (extChartAt I a z) := by
  rw [R.agrees z hz hw,R'.agrees z hz hw']
  constructor
  · rintro ⟨he,hd⟩
    refine ⟨congrArg (extChartAt J b) he,?_⟩
    ext u
    obtain ⟨v,rfl⟩ := (chartD_invertible I hz).surjective u
    rw [R.deriv hz hw hf,R'.deriv hz hw' hf',he,hd]
  · rintro ⟨he,hd⟩
    have hu := (extChartAt J b).injOn (R.mapsTo z hz hw) (R'.mapsTo z hz hw') he
    refine ⟨hu,ContinuousLinearMap.ext fun v => ?_⟩
    have hm := DFunLike.congr_fun hd (chartD I a z v)
    rw [R.deriv hz hw hf,R'.deriv hz hw' hf',← hu] at hm
    exact (chartD_invertible J (R.mapsTo z hz hw)).injective hm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G : E → Form E} {H' : F → Form F} {U : Set E} {V : Set F}

theorem IsometryOn.pullback (hf : IsometryOn I J g h A f) (hp : p ∈ A)
    (hd : finrank ℝ E = finrank ℝ F)
    (R : MetricRepresentative I g a p G U) (S : MetricRepresentative J h b (f p) H' V) :
    ∃ (φ : E → F) (D : Set E), ChartRepresentative I J f a b p φ D ∧ D ⊆ U ∧
      MetricPullbackOn φ G H' ((extChartAt I a).target ∩ D) D V := by
  obtain ⟨φ,W,Hφ⟩ := hf.extensions p hp a b R.source S.source
  obtain ⟨O,ho,hm,he⟩ := chart_neighbourhood R.source hf.openSet hp
  let D := (U ∩ O) ∩ (W ∩ φ ⁻¹' V)
  have hopen : IsOpen D := (R.metric.isOpen.inter ho).inter
    (Hφ.smooth.continuousOn.isOpen_inter_preimage Hφ.isOpen S.metric.isOpen)
  have hx : extChartAt I a p ∈ D := by
    refine ⟨⟨R.mem,hm⟩,Hφ.mem,?_⟩
    rw [mem_preimage,Hφ.agrees p R.source Hφ.mem]
    exact S.mem
  have hD : D ⊆ U := fun _ hz => hz.1.1
  have hφ : ContDiffOn ℝ ∞ φ D := Hφ.smooth.mono fun _ hz => hz.2.1
  refine ⟨φ,D,⟨hopen,hx,hφ,fun z hz h => Hφ.mapsTo z hz h.2.1,
    fun z hz h => Hφ.agrees z hz h.2.1⟩,hD,R.metric.mono hopen hD,S.metric,hφ,
    (uniqueDiffOn_extChartAt_target a).inter hopen,inter_subset_right,
    fun _ hy => hy.2.2.2,hd,?_⟩
  intro y hy u v
  obtain ⟨z,hz,rfl⟩ := (extChartAt I a).surjOn hy.1
  have hw := hy.2.2.1
  have hA := he z hz hy.2.1.2
  have hv : φ (extChartAt I a z) ∈ V := hy.2.2.2
  rw [Hφ.agrees z hz hw] at hv
  obtain ⟨u,rfl⟩ := (chartD_invertible I hz).surjective u
  obtain ⟨v,rfl⟩ := (chartD_invertible I hz).surjective v
  rw [R.eval hz hy.2.1.1,Hφ.deriv hz hw (hf.differentiable hA),
    Hφ.deriv hz hw (hf.differentiable hA),Hφ.agrees z hz hw,
    S.eval (Hφ.mapsTo z hz hw) hv,hf.metric z hA]

end Curvature.Registration
