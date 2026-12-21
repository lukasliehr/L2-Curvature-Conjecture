import Curvature.WaveAtlas.Images.Trace

/-!
# Transport to the product using only a local wave patch

In `st:fd203-3:product` and `st:fd203-3:images` the target
coefficient field need only be regular on the open slab. A
preferred chart of the product reduces the comparison to
a local pullback between open coordinate sets.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas

open Chart
local notation "F" => 𝓘(ℝ,Einstein.X)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} (hg : SmoothMetric 𝓘(ℝ,E) g) {U : Set M} (ho : IsOpen U)
    {e : M → Einstein.X} (he : ContMDiffOn 𝓘(ℝ,E) F ∞ e U) (hd : finrank ℝ E = 4)
    {G : Einstein.X → Einstein.Sym 4} {O : Set Einstein.X} (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ G O) (hu : MapsTo G O Einstein.regular) (hm : MapsTo e U O)
    (h : ∀ p ∈ U, ∀ v w, g p v w = Einstein.metric G (e p)
      (mvfderiv 𝓘(ℝ,E) e p v) (mvfderiv 𝓘(ℝ,E) e p w)) {p : M}

local notation "I" => 𝓘(ℝ,E)

include ho he hd hO hG hu hm h

theorem chart_transport (hp : p ∈ U) :
    ∃ W, extChartAt I p p ∈ W ∧
      MetricPullbackOn (e ∘ (extChartAt I p).symm) (hg.representative p)
        (Einstein.metric G) W W O := by
  obtain ⟨A,hA⟩ := hg.representative_spec p
  let c := extChartAt I p
  let W := (c.target ∩ c.symm ⁻¹' U) ∩ A
  have hc : ContMDiffOn 𝓘(ℝ,E) I ∞ c.symm c.target := contMDiffOn_extChartAt_symm _
  have hw : IsOpen W := (hc.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target _) ho).inter hA.metric.isOpen
  have ht : c p ∈ W := ⟨⟨c.map_source hA.source,by rwa [mem_preimage,c.left_inv hA.source]⟩,hA.mem⟩
  have hf : ContDiffOn ℝ ∞ (e ∘ c.symm) W :=
    contMDiffOn_iff_contDiffOn.mp (he.comp (hc.mono fun _ hy => hy.1.1) fun _ hy => hy.1.2)
  refine ⟨W,ht,hA.metric.mono hw inter_subset_right,Einstein.isMetricOn hO hG hu,
    hf,hw.uniqueDiffOn,Subset.rfl,fun _ hy => hm hy.1.2,?_,?_⟩
  · simpa [Einstein.X,Sobolev.Domain] using hd
  intro y hy v w
  obtain ⟨x,hx,rfl⟩ := c.surjOn hy.1.1
  obtain ⟨v,rfl⟩ := (chartD_invertible I hx).surjective v
  obtain ⟨w,rfl⟩ := (chartD_invertible I hx).surjective w
  have hxU : x ∈ U := by
    have hh : c.symm (c x) ∈ U := hy.1.2
    rwa [c.left_inv hx] at hh
  have hh : (e ∘ c.symm) ∘ c =ᶠ[𝓝 x] e := by
    filter_upwards [extChartAt_source_mem_nhds' hx] with z hz
    exact congrArg e (c.left_inv hz)
  have heq := hh.mfderiv_eq («I» := I) (I' := F)
  have hdf := ((hf.contDiffAt (hw.mem_nhds hy)).differentiableAt (by simp)).mdifferentiableAt
  have hdc : MDifferentiableAt I I c x :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  rw [mfderiv_comp _ hdf hdc,mfderiv_eq_fderiv] at heq
  have hv (u : TangentSpace I x) :
      fderiv ℝ (e ∘ c.symm) (c x) (chartD I p x u) = mvfderiv I e x u :=
    DFunLike.congr_fun heq u
  rw [hA.eval hx hy.2,h _ hxU,Function.comp_apply,c.left_inv hx,hv,hv]

theorem chart_wave (hp : p ∈ U) (i : Fin 4) :
    hg.wave (fun z => e z i) p = Einstein.scalarWave G (Einstein.coordinate i) (e p) := by
  let ℓ := EuclideanSpace.proj (𝕜 := ℝ) i
  have hs : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ (fun z => e z i) U :=
    ℓ.contDiff.contMDiff.comp_contMDiffOn he
  obtain ⟨W,hx,H⟩ := chart_transport hg ho he hd hO hG hu hm h hp
  rw [hg.wave_chart ho hp BoundarylessManifold.isInteriorPoint hs,
    wave_trace hO hG hu (u := Einstein.coordinate i) ℓ.contDiff.contDiffOn (hm hp)]
  have heq := trace_linear H ℓ hx
  rw [Function.comp_apply,
    (extChartAt I p).left_inv (mem_extChartAt_source _)] at heq
  exact heq

theorem chart_vacuum (hp : p ∈ U) (hv : Chart.ricci (Einstein.metric G) (e p) = 0) :
    hg.ricciJet 0 p = 0 := by
  obtain ⟨W,hx,H⟩ := chart_transport hg ho he hd hO hG hu hm h hp
  ext v
  change hg.ricciValue p (v 0) (v 1) = 0
  rw [hg.ricciValue_eq,H.ricci_map hx,Function.comp_apply,
    (extChartAt I p).left_inv (mem_extChartAt_source _),hv]
  rfl

end Curvature.WaveAtlas
