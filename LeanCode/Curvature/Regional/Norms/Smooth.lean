import Curvature.Regional.Norms.Continuity
import Curvature.Cartan.CurvatureSign

/-!
# From a smooth tensor germ to continuous frame entries

For `st:global-maximal:regional-norms`, smoothness on any neighbourhood
of D suffices for the regional estimates. The transition formula uses
the full frame and all extended-chart columns, also at the caps.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Regional

open Registration
local notation "A" => 𝓡∂ 4
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {terminal : Bool} {R : UnitSlab terminal} {m : ℕ} {D : Set R.M}
    {W : Field R m} {p : R.M}

private theorem moving (q : R.M) (hq : q ∈ (extChartAt A p).source)
    (b : Basis Slot ℝ E₄) (j : Fin m → Slot) :
    Tensor.components (R.C.frame q) 0 m (W q) (Fin.elim0,j) =
      ∑ k : Fin m → Slot, (∏ i, b.dualBasis (k i) (chartD A p q (R.C.e (j i) q))) *
        Coarea.tensorEntry A b W p Fin.elim0 k (extChartAt A p q) := by
  let c := Cap.preferred R.C.atlas p
  have hc : q ∈ c.chart.source := by
    change q ∈ (chartAt (EuclideanHalfSpace 4) p).source
    rwa [extChartAt_source] at hq
  rw [Tensor.components_transition (c.basis R.C.atlas hc b)]
  simp only [Fintype.sum_subsingleton _ Fin.elim0,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := Cap.entries_apply b W c R.C.atlas hc Fin.elim0 k
  rw [← h]
  apply congrArg (· * Cap.entries b W c ((c.chart.extend A) q) Fin.elim0 k)
  exact Finset.prod_congr rfl fun i _ => by
    rw [Tensor.transition_apply,c.dual_apply R.C.atlas hc]
    rfl

theorem continuous_of_smooth {O : Set R.M} {b : Basis Slot ℝ E₄}
    (hw : Cartan.TensorSmoothOn A b W O) (hd : D ⊆ O) : ContinuousFieldOn R W D := by
  intro j x hx
  have hx' := mem_extChartAt_source (I := A) x
  have hc := continuousAt_extChartAt' hx'
  have he (k : Fin m → Slot) :
      ContinuousAt (fun q => Coarea.tensorEntry A b W x Fin.elim0 k (extChartAt A x q)) x := by
    obtain ⟨f,U,ho,hm,hf,ha⟩ := hw x (hd hx) x hx' Fin.elim0 k
    apply ((hf.continuousOn.continuousAt (ho.mem_nhds hm)).comp hc).congr
    filter_upwards [extChartAt_source_mem_nhds' hx',hc.preimage_mem_nhds (ho.mem_nhds hm)]
      with q hq hu
    exact ha ⟨(extChartAt A x).map_source hq,hu⟩
  have hf (i l : Slot) : ContinuousAt (fun q => b.dualBasis i (chartD A x q (R.C.e l q))) x := by
    obtain ⟨f,U,h⟩ := R.C.smooth l x x hx'
    have h₀ := (h.smooth.continuousOn.continuousAt (h.isOpen.mem_nhds h.mem)).comp hc
    apply (((b.dualBasis i).continuous_of_finiteDimensional).continuousAt.comp h₀).congr
    filter_upwards [extChartAt_source_mem_nhds' hx',hc.preimage_mem_nhds (h.isOpen.mem_nhds h.mem)]
      with q hq hu
    exact congrArg (b.dualBasis i) (h.eval hq hu)
  apply ContinuousAt.continuousWithinAt
  have h : ContinuousAt (fun q => ∑ k : Fin m → Slot,
      (∏ i, b.dualBasis (k i) (chartD A x q (R.C.e (j i) q))) *
        Coarea.tensorEntry A b W x Fin.elim0 k (extChartAt A x q)) x :=
    tendsto_finsetSum Finset.univ fun k _ =>
      (tendsto_finsetProd Finset.univ fun i _ => (hf (k i) (j i)).tendsto).mul (he k).tendsto
  apply h.congr
  filter_upwards [extChartAt_source_mem_nhds' hx'] with q hq
  exact (moving (W := W) q hq b j).symm

theorem curvature_continuous (R : UnitSlab terminal) (D : Set R.M) :
    ContinuousFieldOn R (R.C.metric.jetTensor 0) D :=
  continuous_of_smooth (Cartan.curvature_smooth R.C.atlas R.C.metric.toSmoothMetric
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis D 0) Subset.rfl

theorem curvature_weyl (R : UnitSlab terminal) (p : R.M) :
    Weyl R p (R.C.metric.jetTensor 0 p) := by
  letI := tangent_finite A p
  apply Bel.isWeyl_of_entries (show Observer.LorentzFrame (R.C.metric.flat p).toLinearMap
    (R.C.frame p) 0 from R.C.orthonormal p)
  rw [Cartan.ReferenceSlab.curvature_tensor]
  exact R.cartan.weyl_entries p

end Curvature.Regional
