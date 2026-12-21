import Curvature.Measure.Coarea.FoliationChart.Volume
import Curvature.Registration.ChartCover
import Mathlib.Topology.Order.IsLUB

/-!
# Open sets, continuous lengths and volume

For `st:fm195-1:open-volume`, choose countably many relatively compact
coordinate balls. The extended supremum identities work for every
dense set and also for the empty manifold. Only continuity of the length
is required for the vanishing criterion.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SecondCountableTopology M] {g : BilinearField 𝓘(ℝ,E) M}

local notation "I" => 𝓘(ℝ,E)

theorem countable_coordinate_balls [T2Space M] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] :
    (∃ D : Set M, D.Countable ∧ Dense D) ∧
    ∃ (s : Set M) (r : M → ℝ), s.Countable ∧
      (⋃ p ∈ s, (chartAt E p).symm '' ball (chartAt E p p) (r p)) = univ ∧
      ∀ p : M, let χ := chartAt E p
               let U := χ.symm '' ball (χ p) (r p)
               χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M ∧ 0 < r p ∧
               closedBall (χ p) (r p) ⊆ χ.target ∧
               p ∈ U ∧ IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ χ.source := by
  choose r hr ht using fun p : M => Metric.nhds_basis_closedBall.mem_iff.mp
    ((chartAt E p).open_target.mem_nhds ((chartAt E p).map_source (mem_chart_source E p)))
  let U := fun p : M => (chartAt E p).symm '' ball (chartAt E p p) (r p)
  have ho (p : M) : IsOpen (U p) :=
    (chartAt E p).symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans (ht p))
  have hm (p : M) : p ∈ U p :=
    ⟨_,mem_ball_self (hr p),(chartAt E p).left_inv (mem_chart_source _ _)⟩
  obtain ⟨s,hs,hcov⟩ := HarmonicBackground.second_countable_cover (K := univ) U ho
    (fun p _ => mem_iUnion.mpr ⟨p,hm p⟩)
  refine ⟨TopologicalSpace.exists_countable_dense M,s,r,hs,eq_univ_of_univ_subset hcov,fun p => ?_⟩
  let χ := chartAt E p
  let K := χ.symm '' closedBall (χ p) (r p)
  have hk : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (χ.symm.continuousOn.mono (ht p))
  have hsub : closure (U p) ⊆ K := closure_minimal (image_mono ball_subset_closedBall) hk.isClosed
  refine ⟨chart_mem_maximalAtlas p,hr p,ht p,hm p,ho p,hk.of_isClosed_subset isClosed_closure hsub,?_⟩
  exact hsub.trans (image_subset_iff.mpr fun _ hy => χ.map_target (ht p hy))

namespace IsRiemannian

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hg : IsRiemannian 𝓘(ℝ,E) g)
    (b : OrthonormalBasis ι ℝ E)

theorem open_volume : SigmaFinite (hg.volumeMeasure b) ∧ (hg.volumeMeasure b).IsOpenPosMeasure :=
  ⟨(hg.volumeMeasure_properties b).2.2,⟨fun _ ho hn => (Coarea.volume_open_pos b hg ho hn).ne'⟩⟩

theorem continuous_sup {D : Set M} (hd : Dense D) {f : M → ℝ≥0∞} (hf : Continuous f) :
    (⨆ p : D, f p) = (⨆ p, f p) ∧
      (⨆ p, f p) = essSup f (hg.volumeMeasure b) := by
  refine ⟨hd.ciSup' hf,le_antisymm (iSup_le fun p => ?_)
    (essSup_le_of_ae_le _ (.of_forall (le_iSup f)))⟩
  by_contra! h
  let U := {x | essSup f (hg.volumeMeasure b) < f x}
  have ho : IsOpen U := isOpen_lt continuous_const hf
  have hn := Coarea.volume_open_pos b hg ho ⟨p,h⟩
  have ha := ENNReal.ae_le_essSup (μ := hg.volumeMeasure b) f
  exact hn.ne' (measure_mono_null (fun _ hx => not_le.mpr hx) (ae_iff.mp ha))

theorem continuous_length_sup {D : Set M} (hd : Dense D) {f : M → ℝ} (hf : Continuous f) :
    (⨆ p : D, ENNReal.ofReal (f p)) = (⨆ p, ENNReal.ofReal (f p)) ∧
      (⨆ p, ENNReal.ofReal (f p)) = essSup (fun p => ENNReal.ofReal (f p)) (hg.volumeMeasure b) :=
  hg.continuous_sup b hd (ENNReal.continuous_ofReal.comp hf)

theorem length_zero {f : M → ℝ} (hf : Continuous f)
    (hn : eLpNorm f 2 (hg.volumeMeasure b) = 0) : ∀ p, f p = 0 := by
  letI := (hg.open_volume b).2
  have he : f =ᵐ[hg.volumeMeasure b] 0 :=
    (eLpNorm_eq_zero_iff hf.aestronglyMeasurable (by norm_num : (2:ℝ≥0∞) ≠ 0)).mp hn
  exact fun p => congrFun (Measure.eq_of_ae_eq he hf continuous_const) p

theorem tensor_zero {r s : ℕ} {F : Tensor.Field E M r s}
    (hf : Continuous fun p => hg.tensorNorm (F p))
    (hn : eLpNorm (fun p => hg.tensorNorm (F p)) 2 (hg.volumeMeasure b) = 0) :
    ∀ p, F p = 0 := by
  intro p
  by_contra h
  exact (Real.sqrt_pos.mpr (hg.tensorPair_positive h)).ne' (hg.length_zero b hf hn p)

end IsRiemannian
end Curvature
