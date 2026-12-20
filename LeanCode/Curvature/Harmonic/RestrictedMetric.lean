import Curvature.Harmonic.Chart
import Curvature.Geometry.Distance

/-!
# Restriction of a Riemannian metric to an open submanifold

Lemma 17.12, `st:x3-019:component`. The open subtype uses the preferred
charts restricted from the ambient manifold. In those charts the
differential of inclusion is the identity.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic
open Atlas
local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) (U : Opens M)

def restrictMetric (g : BilinearField I M) : BilinearField I U := fun p => g p.val

theorem inclusion_derivative (p : U) :
    mfderiv I I (Subtype.val : U → M) p = ContinuousLinearMap.id ℝ _ := by
  have hd := (contMDiff_subtype_val («I» := 𝓘(ℝ, X)) (U := U) (n := ∞) p).mdifferentiableAt (by simp)
  have he : (extChartAt I p.val) ∘ (Subtype.val : U → M) = (extChartAt I p : U → X) := rfl
  have hc : MDifferentiableAt I I (extChartAt I p.val) p.val :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (n := ∞) p.val)
      (mem_chart_source X p.val)).mdifferentiableAt (by simp)
  have h := mfderiv_comp p hc hd
  rw [he,mfderiv_extChartAt_self,mfderiv_extChartAt_self] at h
  exact h.symm

theorem inclusion_coefficients {χ : OpenPartialHomeomorph U X}
    {ξ : OpenPartialHomeomorph M X} {p : U}
    (hχ : χ ∈ maximalAtlas I ∞ U) (hp : p ∈ χ.source)
    (hξ : ξ ∈ maximalAtlas I ∞ M) (hp' : p.val ∈ ξ.source)
    (he : ∀ z ∈ χ.source, χ z = ξ z.val) :
    coefficients χ (restrictMetric U g) (χ p) = coefficients ξ g (ξ p.val) := by
  have hd := (contMDiff_subtype_val («I» := 𝓘(ℝ, X)) (U := U) (n := ∞) p).mdifferentiableAt (by simp)
  have hi : ξ ∘ (Subtype.val : U → M) ∘ χ.symm =ᶠ[𝓝 (χ p)] id := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hp)] with y hy
    exact (he _ (χ.map_target hy)).symm.trans (χ.right_inv hy)
  have hd' (u : X) : (differential hχ hp).symm u = (differential hξ hp').symm u := by
    have hh := coordinate_deriv hχ hp hξ hp' hd u
    rw [hi.fderiv_eq, fderiv_id, inclusion_derivative] at hh
    exact (differential hξ hp').eq_symm_apply.mpr hh.symm
  ext u v
  rw [coefficients_apply hχ hp, coefficients_apply hξ hp']
  exact congrArg₂ (g p.val · ·) (hd' u) (hd' v)

include hg in
theorem restrict_riemannian : IsRiemannian I (restrictMetric U g) := by
  refine ⟨smoothMetric_iff_entries.mpr
    ⟨fun p => hg.symm p.val,fun p => hg.nondegenerate p.val,?_⟩,fun p => hg.positive p.val⟩
  apply (smoothEntries_iff_preferred _).mpr
  intro p
  have hh := (smoothEntries_iff_preferred _).mp
    (smoothMetric_iff_entries.mp hg.toSmoothMetric).2.2 p.val
  apply hh.congr_of_eventuallyEq
  filter_upwards [(chartAt X p).open_target.mem_nhds
    ((chartAt X p).map_source (mem_chart_source X p))] with y hy
  obtain ⟨z,hz,rfl⟩ := (chartAt X p).surjOn hy
  exact inclusion_coefficients U (chart_mem_maximalAtlas p) hz
    (chart_mem_maximalAtlas p.val) (by
      rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hz
      exact hz) (fun _ _ => rfl)

end Curvature.Harmonic
