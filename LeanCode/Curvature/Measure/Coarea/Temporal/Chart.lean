import Curvature.Measure.Coarea.Temporal.Basic
import Curvature.Measure.Coarea.FoliationChart.Linear

/-!
# Interior C¹ coordinates with the clock as first coordinate

In `st:coarea:temporal-density` the ambient metric is smooth, while the
adapted chart and its inverse only need to be continuously differentiable.
We work in the open part of each extended chart, including when the
ambient model is a half-space.
-/

open Filter Set Module Manifold
open scoped Manifold Topology ContDiff
noncomputable section

namespace Curvature.Coarea

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M]

structure TemporalChart (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (t : M → ℝ) (D : E ≃L[ℝ] ℝ × V) extends MetricCoordinates I M where
  source_open : IsOpen source
  subset : target ⊆ I.interior M
  time : ∀ y ∈ source, t (toFun y) = (D y).1

variable {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {t : M → ℝ}
    {D : E ≃L[ℝ] ℝ × V} {p : M} {y : E}

namespace TemporalChart

variable (X : TemporalChart I t D)

theorem inv_time (hp : p ∈ X.target) : (D (X.invFun p)).1 = t p := by
  rw [← X.time _ (X.map_target' hp),X.right_inv' hp]

theorem dt (hy : y ∈ X.source) (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t) (v : E) :
    mvfderiv I t (X.toFun y) (X.paramD y v) = (D v).1 := by
  let L := (ContinuousLinearMap.fst ℝ ℝ V).comp D.toContinuousLinearMap
  have he : t ∘ X.toFun =ᶠ[𝓝 y] L := (X.source_open.eventually_mem hy).mono X.time
  have hf := (X.parametrization.contMDiffAt (X.source_open.mem_nhds hy)).mdifferentiableAt
    one_ne_zero
  have hd := mfderiv_comp y (ht.mdifferentiable one_ne_zero (X.toFun y)) hf
  rw [mfderiv_eq_fderiv,he.fderiv_eq,L.fderiv] at hd
  rw [MetricCoordinates.paramD,mfderivWithin_of_mem_nhds (X.source_open.mem_nhds hy)]
  exact (DFunLike.congr_fun hd v).symm

end TemporalChart

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I ∞ M]

theorem temporal_chart (D : E ≃L[ℝ] ℝ × V) (hp : I.IsInteriorPoint p)
    (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t) (hd : Function.Surjective (mvfderiv I t p)) :
    ∃ X : TemporalChart I t D, p ∈ X.target := by
  let X := MetricCoordinates.preferred I p
  let O := interior X.source
  have hx : X.invFun p ∈ O := I.isInteriorPoint_iff.mp hp
  have hs : ContDiffOn ℝ 1 (t ∘ X.toFun) O := contMDiffOn_iff_contDiffOn.mp
    (ht.comp_contMDiffOn (X.parametrization.mono interior_subset))
  have hi : Function.Surjective (fderiv ℝ (t ∘ X.toFun) (X.invFun p)) := by
    intro w
    obtain ⟨v,rfl⟩ := hd w
    refine ⟨chartD I p p v,?_⟩
    rw [← fderivWithin_of_mem_nhds (𝕜 := ℝ) (mem_interior_iff_mem_nhds.mp hx)]
    exact Current.scalar_entry_deriv_at (ht.mdifferentiable one_ne_zero p)
      (mem_extChartAt_source p) v
  obtain ⟨ψ,hpψ,hsub,h₁,h₂,he⟩ := local_coordinates_of_le le_rfl D isOpen_interior hx hs hi
  let Y := ψ.symm.toPartialEquiv.trans X.toPartialEquiv
  have hopen : IsOpen Y.source := by
    have heq : Y.source = ψ.target :=
      inter_eq_left.mpr fun y hy => show ψ.symm y ∈ X.source from interior_subset (hsub (ψ.map_target hy))
    rw [heq]
    exact ψ.open_target
  have htgt : IsOpen Y.target :=
    X.coordinates.continuousOn.isOpen_inter_preimage X.target_open ψ.open_source
  have hb : @MeasurableSet E (borel E) Y.source := by
    letI := borel E
    letI : BorelSpace E := ⟨rfl⟩
    exact hopen.measurableSet
  have hf : ContMDiffOn 𝓘(ℝ,E) I 1 Y Y.source :=
    X.parametrization.comp (h₂.contMDiffOn.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have hg : ContMDiffOn I 𝓘(ℝ,E) 1 Y.symm Y.target :=
    h₁.contMDiffOn.comp (X.coordinates.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  refine ⟨⟨⟨Y,hb,hopen.uniqueDiffOn,htgt,hf,hg⟩,hopen,?_,?_⟩,mem_extChartAt_source p,hpψ⟩
  · intro z hz
    have hz' : z ∈ (extChartAt I p).source := hz.1
    rw [extChartAt_source] at hz'
    exact (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := I) one_ne_zero
      (chart_mem_atlas H p) hz').mpr (hsub hz.2)
  · intro y hy
    exact (he (ψ.symm y)).symm.trans (congrArg (fun z => (D z).1) (ψ.right_inv hy.1))

end Curvature.Coarea
