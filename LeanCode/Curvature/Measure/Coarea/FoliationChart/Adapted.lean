import Curvature.Measure.Coarea.FoliationChart.Linear
import Curvature.Measure.Coarea
import Curvature.Measure.ChartDensity.Slice

/-!
# Adapted charts for regular level sets

`st:coarea:foliation-chart` (i). The model splitting is fixed before
choosing the chart, so every point uses the same normal and free
coordinate spaces. The normal coordinates equal the specified map
throughout the chart source.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Coarea

variable {V N E M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace V M]

local notation "I" => 𝓘(ℝ,V)

structure AdaptedChart (U : Set M) (u : M → N) (split : V ≃L[ℝ] N × E) where
  chart : OpenPartialHomeomorph M V
  smooth : chart ∈ maximalAtlas I ∞ M
  subset : chart.source ⊆ U
  coordinates : ∀ p ∈ chart.source, (split (chart p)).1 = u p

variable {U : Set M} {u : M → N} {split : V ≃L[ℝ] N × E} {p : M}

def AdaptedChart.slice (A : AdaptedChart U u split) (c : N) :
    SliceChart (V := V) N E {x | x ∈ U ∧ u x = c} where
  chart := A.chart
  smooth := A.smooth
  split := split
  level := c
  slice x hx := by simp only [mem_setOf, and_iff_right (A.subset hx),A.coordinates _ hx]

theorem AdaptedChart.differential_fst (A : AdaptedChart U u split) (hp : p ∈ A.chart.source)
    (v : TangentSpace I p) :
    (split (Atlas.differential A.smooth hp v)).1 = mvfderiv I u p v := by
  let L := (ContinuousLinearMap.fst ℝ N E).comp split.toContinuousLinearMap
  have he : L ∘ A.chart =ᶠ[𝓝 p] u := A.chart.open_source.eventually_mem hp |>.mono A.coordinates
  have hd := (contMDiffAt_of_mem_maximalAtlas A.smooth hp).mdifferentiableAt (by simp)
  have hl := L.differentiableAt.mdifferentiableAt (x := A.chart p)
  change _ = mfderiv I 𝓘(ℝ,N) u p v
  rw [← he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ,N)),mfderiv_comp p hl hd,mfderiv_eq_fderiv,L.fderiv]
  rfl

variable [IsManifold 𝓘(ℝ,V) ∞ M]

omit [IsManifold 𝓘(ℝ,V) ∞ M] in
private theorem coordinate_surjective {χ : OpenPartialHomeomorph M V}
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (hu : ContMDiffAt I 𝓘(ℝ,N) ∞ u p) (hd : Function.Surjective (mvfderiv I u p)) :
    Function.Surjective (fderiv ℝ (u ∘ χ.symm) (χ p)) := by
  have hi := (contMDiffAt_symm_of_mem_maximalAtlas hχ (χ.map_source hp)).mdifferentiableAt
    (by simp)
  intro w
  obtain ⟨v,rfl⟩ := hd w
  refine ⟨Atlas.differential hχ hp v,?_⟩
  rw [← mfderiv_eq_fderiv, mfderiv_comp_of_eq (hu.mdifferentiableAt (by simp)) hi
    (χ.left_inv hp), χ.left_inv hp]
  change mvfderiv I u p ((Atlas.differential hχ hp).symm (Atlas.differential hχ hp v)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ N] [FiniteDimensional ℝ E]

theorem adapted_chart (split : V ≃L[ℝ] N × E) (ho : IsOpen U) (hp : p ∈ U)
    (hu : ContMDiffOn I 𝓘(ℝ,N) ∞ u U)
    (hd : Function.Surjective (mvfderiv I u p)) :
    ∃ A : AdaptedChart U u split, p ∈ A.chart.source := by
  let χ := chartAt V p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  have hp' : p ∈ χ.source := mem_chart_source _ _
  let O := χ.target ∩ χ.symm ⁻¹' U
  have hO := χ.isOpen_inter_preimage_symm ho
  have hx : χ p ∈ O := ⟨χ.map_source hp',by simpa only [mem_preimage,χ.left_inv hp'] using hp⟩
  have hs : ContDiffOn ℝ ∞ (u ∘ χ.symm) O := contMDiffOn_iff_contDiffOn.mp
    (hu.comp ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left) inter_subset_right)
  have hi := coordinate_surjective hχ hp' (hu.contMDiffAt (ho.mem_nhds hp)) hd
  obtain ⟨ψ,hpψ,hsub,h₁,h₂,he⟩ := local_coordinates split hO hx hs hi
  have ht : χ.trans ψ ∈ maximalAtlas I ∞ M := by
    apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
    exact ⟨h₁.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas hχ).mono (fun _ hz => hz.1))
      (fun _ hz => hz.2), (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp
      (h₂.contMDiffOn.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)⟩
  refine ⟨⟨χ.trans ψ,ht,?_,?_⟩,hp',hpψ⟩
  · intro z hz
    have H : χ.symm (χ z) ∈ U := (hsub hz.2).2
    rwa [χ.left_inv hz.1] at H
  · intro z hz
    exact (he (χ z)).trans (congrArg u (χ.left_inv hz.1))

theorem embedded_level (split : V ≃L[ℝ] N × E) (he : 1 ≤ finrank ℝ E)
    (ho : IsOpen U) (hu : ContMDiffOn I 𝓘(ℝ,N) ∞ u U)
    (hd : ∀ p ∈ U, Function.Surjective (mvfderiv I u p)) (c : N) :
    IsEmbeddedSlice (V := V) N E {x | x ∈ U ∧ u x = c} := by
  refine ⟨he,fun p hp => ?_⟩
  obtain ⟨A,hA⟩ := adapted_chart split ho hp.1 hu (hd p hp.1)
  exact ⟨A.slice c,hA⟩

end Curvature.Coarea
