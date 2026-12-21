import Curvature.Einstein.HarmonicData.Second

/-!
# Cauchy data of a metric with unit lapse and zero shift

Lemma 27.19 (`st:einstein-b:harmonic-data`). The gauge and the
connection both use the same within derivative of the C¹ metric.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein
open Sobolev (axis)
open CanonicalData (patch sliceIn pairing normal secondForm derivativeNormal g₀ g₁)
open CanonicalSlab (metric_pair)

namespace HarmonicData
variable {J : Time.Domain} {U : Set SpatialVector} {g : X → Sym 4}
    (P : HarmonicData J U g) {x : SpatialVector}

include P

theorem gauge_time (hx : x ∈ U) :
    gauge (g (point 0 x)) (jetWithin (patch J U) g (point 0 x)) 0 =
      -(1/2:ℝ) * (jetWithin (patch J U) g (point 0 x) 0).val 0 0 +
      CanonicalData.trace (first g) (secondForm (patch J U) g) x := by
  simp only [gauge,gaugePolynomial,jetArray,P.inverse hx,Fin.sum_univ_succ (n := 3),
    P.spatial_jet hx,block_zero,prepend_zero,block_succ,prepend_succ,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero,add_zero,zero_add,CanonicalData.trace,P.second hx]
  simp only [zero_sub,neg_mul]
  ring

theorem gauge_space (hx : x ∈ U) (i : Fin 3) :
    gauge (g (point 0 x)) (jetWithin (patch J U) g (point 0 x)) i.succ =
      -(jetWithin (patch J U) g (point 0 x) 0).val 0 i.succ +
      CanonicalData.shift (first g) x i := by
  simp only [gauge,gaugePolynomial,jetArray,P.inverse hx,Fin.sum_univ_succ (n := 3),
    P.spatial_jet hx,block_zero,prepend_zero,block_succ,prepend_succ,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero,add_zero,zero_add,Matrix.of_apply,mul_zero,
    sub_zero,neg_one_mul]
  rfl

theorem hasData_iff :
    HasData (patch J U) g (g₀ (first g)) (g₁ (first g) (secondForm (patch J U) g)) ↔
      ∀ x ∈ U, ∀ i, gauge (g (point 0 x)) (jetWithin (patch J U) g (point 0 x)) i = 0 := by
  refine ⟨fun hd _ hx => P.patch_data.gauge_zero P.zero P.smooth hd hx,?_⟩
  intro hc x hx
  have hu := (CanonicalData.mem_patch.mp hx).2
  refine ⟨P.initial hu,Subtype.ext ?_⟩
  rw [P.patch_data.g₁_val hu]
  have hs (i : Fin 3) := (P.gauge_space hu i).symm.trans (hc x hu i.succ)
  ext a b
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero =>
      simp only [block_zero,prepend_zero]
      linarith [(P.gauge_time hu).symm.trans (hc x hu 0)]
    | succ i =>
      simp only [block_zero,prepend_succ]
      linarith [hs i]
  | succ i =>
    cases b using Fin.cases with
    | zero =>
      rw [(symm _).apply]
      simp only [block_succ,prepend_zero]
      linarith [hs i]
    | succ j =>
      simp only [block_succ,prepend_succ,Matrix.smul_apply,smul_eq_mul,P.second hu]
      ring


open MeasureTheory in
/-- The gauge may also be stated almost everywhere on the open
spatial patch. Only continuity of the within first jet is needed. -/
theorem hasData_of_ae
    (hc : ∀ᵐ x ∂volume.restrict U, ∀ i,
      gauge (g (point 0 x)) (jetWithin (patch J U) g (point 0 x)) i = 0) :
    HasData (patch J U) g (g₀ (first g)) (g₁ (first g) (secondForm (patch J U) g)) := by
  have hm : MapsTo (point 0) U (patch J U) :=
    fun _ hx => CanonicalData.mem_patch.mpr ⟨P.zero,hx⟩
  have ht : ContinuousOn (fun x => jetWithin (patch J U) g (point 0 x) 0) U :=
    ((P.smooth.continuousOn_fderivWithin (CanonicalData.patch_uniqueDiff J P.openSet)
      le_rfl).clm_apply continuousOn_const).comp CanonicalData.slice_smooth.continuous.continuousOn hm
  have he (i j : Fin 4) :
      ContinuousOn (fun x => (jetWithin (patch J U) g (point 0 x) 0).val i j) U :=
    ((entry 4 i j).comp (selfAdjoint.submodule ℝ (Mat 4)).subtypeL).continuous.comp_continuousOn ht
  apply P.hasData_iff.mpr
  intro x hx i
  have hh : ContinuousOn (fun x => gauge (g (point 0 x))
      (jetWithin (patch J U) g (point 0 x)) i) U := by
    cases i using Fin.cases with
    | zero =>
      exact ((continuousOn_const.mul (he 0 0)).add P.patch_data.trace_continuous).congr
        (fun _ hx => P.gauge_time hx)
    | succ i =>
      exact ((he 0 i.succ).neg.add (P.patch_data.shift_continuous i)).congr
        (fun _ hx => P.gauge_space hx i)
  exact Measure.eqOn_of_ae_eq (μ := volume) (g := fun _ => (0:ℝ))
    (hc.mono fun _ h => h i) hh continuousOn_const
    (by rw [P.openSet.interior_eq]; exact subset_closure) hx

end HarmonicData
end Curvature.Einstein
