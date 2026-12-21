import Curvature.Geometry.Temporal.Regularity
import Curvature.Geometry.Temporal.Notation
import Curvature.Geometry.Temporal.Interior.Basis

/-!
# Continuing a time derivative from the open interval

Lemma 10.49. A relative neighbourhood of an endpoint suffices. Time
derivatives of the components are required only on the small box where
the selected chart is available.

See `st:fd010-1:normal-velocity`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)
open AlongMap (part)
open NormalEvolution (time space contract connection hessian laplacian normSq)
open Parameter (OnBoxes Regular)

namespace Endpoints

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {J : Time.Domain} {U : Set X} {D : Set Model} {z : Model}
    {f v : Model → B}

theorem continuous_time (hd : D ∈ 𝓝[J.carrier ×ˢ U] z) (hz : z ∈ J.carrier ×ˢ U)
    (hu : IsOpen U) (hf : OnBoxes D f) (l : List (Fin 3)) :
    ContinuousWithinAt (Parameter.spatial l f) (J.carrier ×ˢ U) z := by
  obtain ⟨K,V,hm,hk,hn,hv,hs,_,hh⟩ :=
    Parameter.relative_box J.connected J.interior_nonempty hu hz hd
  exact (((hf K V hk hn hv hs).level l).continuous z hm).mono_of_mem_nhdsWithin
    (Parameter.box_mem hm (hh _ hm.1) hv)

theorem continue_deriv (hd : D ∈ 𝓝[J.carrier ×ˢ U] z) (hz : z ∈ J.carrier ×ˢ U)
    (hu : IsOpen U) (hf : OnBoxes D f)
    (hc : ContinuousWithinAt v (J.carrier ×ˢ U) z)
    (he : ∀ᶠ y in 𝓝[interior J.carrier ×ˢ U] z, HasLineDerivAt ℝ f (v y) y (time 3)) :
    HasDerivWithinAt (fun r => f (r,z.2)) (v z) J.carrier z.1 := by
  obtain ⟨K,V,hm,hk,hn,hv,hs,_,hh⟩ :=
    Parameter.relative_box J.connected J.interior_nonempty hu hz hd
  have H := hf K V hk hn hv hs
  have Hm : K ×ˢ V ∈ 𝓝[J.carrier ×ˢ U] z := Parameter.box_mem hm (hh _ hm.1) hv
  have Hc := (H.base.continuousTime z hm).mono_of_mem_nhdsWithin Hm
  have ha : interior J.carrier ×ˢ U ⊆ J.carrier ×ˢ U := prod_mono interior_subset Subset.rfl
  have hi : z ∈ closure (interior J.carrier ×ˢ U) := by
    rw [closure_prod_eq]
    exact ⟨J.subset_closure_interior hz.1,subset_closure hz.2⟩
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hi
  have ht : Parameter.time K f z = v z := by
    refine tendsto_nhds_unique_of_eventuallyEq (Hc.mono ha) (hc.mono ha) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono _ ha Hm,he] with y hy hy' he'
    have hki : y.1 ∈ interior K := by
      have hh' := hh _ hy'.1
      rwa [mem_interior_iff_mem_nhds,← nhdsWithin_eq_nhds.mpr
        (mem_interior_iff_mem_nhds.mp hy.1)]
    rw [← H.part_time (show y ∈ interior K ×ˢ V from ⟨hki,hy'.2⟩)]
    exact he'.lineDeriv
  rw [← ht]
  exact (H.base.hasTime z.1 hm.1 z.2 hm.2).mono_of_mem_nhdsWithin (hh _ hm.1)

omit [NormedSpace ℝ B] in
theorem sum {ι : Type*} [Fintype ι] {P : Type*} [TopologicalSpace P] {x : P} {A : Set P}
    {F : P → ι → B} (h : ∀ i, ContinuousWithinAt (fun y => F y i) A x) :
    ContinuousWithinAt (fun y => ∑ i, F y i) A x :=
  tendsto_finsetSum Finset.univ (fun i _ => h i)

end Endpoints
end Curvature.Temporal
