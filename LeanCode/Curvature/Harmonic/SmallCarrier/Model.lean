import Curvature.Harmonic.SmallCarrier.Basic
import Mathlib.Topology.Homeomorph.TransferInstance

/-!
# A small carrier for a second-countable manifold

Step 1 of `sc:harmonic:radius-theorem`. The point code records membership
in each member of a countable basis. Its range lives in Type 0. Put the
transported topology on this range and transport each atlas member so
that all transition maps remain identical.
-/

open Filter Metric Set Manifold IsManifold TopologicalSpace
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.SmallCarrier

local notation "I" => 𝓘(ℝ, X)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

theorem point_code (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] :
    ∃ β : M → Set ℕ, Function.Injective β := by
  obtain ⟨U,hU⟩ := exists_seq_basis M
  refine ⟨fun x => {i | x ∈ U i},fun x y hxy => ?_⟩
  by_contra h
  obtain ⟨V,⟨i,rfl⟩,hx,hs⟩ := hU.exists_subset_of_mem_open
    (show x ∈ ({y} : Set M)ᶜ from h) isClosed_singleton.isOpen_compl
  have hy : y ∈ U i := (Set.ext_iff.mp hxy i).mp hx
  exact hs hy (mem_singleton y)

private theorem transition (e : N ≃ₜ M) (χ ξ : OpenPartialHomeomorph M X) :
    (e.transOpenPartialHomeomorph χ).symm.trans (e.transOpenPartialHomeomorph ξ) =
      χ.symm.trans ξ := by
  apply OpenPartialHomeomorph.ext
  · intro x
    change ξ (e (e.symm (χ.symm x))) = ξ (χ.symm x)
    rw [e.apply_symm_apply]
  · intro x
    change χ (e (e.symm (ξ.symm x))) = χ (ξ.symm x)
    rw [e.apply_symm_apply]
  · ext x
    change (x ∈ χ.target ∧ e (e.symm (χ.symm x)) ∈ ξ.source) ↔
      (x ∈ χ.target ∧ χ.symm x ∈ ξ.source)
    rw [e.apply_symm_apply]

variable [ChartedSpace X M] (e : N ≃ₜ M)

/-- Use the transported preferred chart at each point. -/
@[implicit_reducible] def inducedCharts : ChartedSpace X N where
  atlas := e.transOpenPartialHomeomorph '' atlas X M
  chartAt p := e.transOpenPartialHomeomorph (chartAt X (e p))
  mem_chart_source p := mem_chart_source X (e p)
  chart_mem_atlas p := ⟨_,chart_mem_atlas X (e p),rfl⟩

variable [IsManifold I ∞ M]

theorem inducedManifold :
    letI := inducedCharts e
    IsManifold I ∞ N := by
  letI := inducedCharts e
  haveI : HasGroupoid N (contDiffGroupoid ∞ I) := by
    constructor
    rintro _ _ ⟨χ,hχ,rfl⟩ ⟨ξ,hξ,rfl⟩
    rw [transition]
    exact HasGroupoid.compatible hχ hξ
  exact IsManifold.mk' _ _ _

def inducedDiffeomorph :
    letI := inducedCharts e
    Diffeomorph I I N M ∞ := by
  letI := inducedCharts e
  letI := inducedManifold e
  refine ⟨e.toEquiv,?_,?_⟩
  · intro p
    refine (contMDiffAt_iff_target_of_mem_source (mem_chart_source X (e p))).mpr
      ⟨e.continuous.continuousAt,?_⟩
    exact contMDiffAt_extChartAt («I» := I) (x := p)
  · intro q
    obtain ⟨p,rfl⟩ := e.surjective q
    have hp : e.symm (e p) ∈ (chartAt X p).source := by
      rw [e.symm_apply_apply]
      exact mem_chart_source X p
    refine (contMDiffAt_iff_target_of_mem_source hp).mpr ⟨e.symm.continuous.continuousAt,?_⟩
    have he : (extChartAt I p : N → X) ∘ e.symm = extChartAt I (e p) := by
      funext y
      change chartAt X (e p) (e (e.symm y)) = chartAt X (e p) y
      rw [e.apply_symm_apply]
    change ContMDiffAt I I ∞ ((extChartAt I p : N → X) ∘ e.symm) (e p)
    rw [he]
    exact contMDiffAt_extChartAt

theorem model (M : Type*) [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace X N) (_ : IsManifold I ∞ N),
      Nonempty (Diffeomorph I I N M ∞) := by
  obtain ⟨β,hβ⟩ := point_code M
  let e := (Equiv.ofInjective β hβ).symm
  letI : TopologicalSpace (range β) := e.topologicalSpace
  let h : range β ≃ₜ M := e.homeomorph
  exact ⟨range β,inferInstance,inducedCharts h,inducedManifold h,⟨inducedDiffeomorph h⟩⟩

end Curvature.Harmonic.SmallCarrier
