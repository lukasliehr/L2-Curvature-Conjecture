import Curvature.Einstein.State.Wave.Coordinates

/-!
# The wave equation in the velocity row

Undoing the normalization on the actual state fibre produces the
velocity row with source −Q. Symmetry of the metric and commutation
of mixed derivatives convert the two off-diagonal sums to the factor
of two in this row. Decoding returns the equation in Sym₄.

See `st:a15-wave:iteration`.
-/

open Filter MeasureTheory Set Module
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

namespace WaveReduction

open Reduction (E State decode toJet)

variable {z : E} {U : State} {D : Fin 4 → State}

theorem restore (hz : z ∈ Reduction.domain)
    (he : D 0 = Reduction.B z U U - ∑ j : Fin 3, Reduction.P z j (D j.succ)) :
    Reduction.A₀ z (D 0) + (∑ j : Fin 3, Reduction.A z j (D j.succ)) =
      Reduction.timeRow (-Reduction.source z U) := by
  rw [he,map_sub,map_sum,Reduction.A₀_B hz]
  simp only [Reduction.A₀_P hz,sub_add_cancel]

theorem velocity_row (hz : z ∈ Reduction.domain)
    (he : D 0 = Reduction.B z U U - ∑ j : Fin 3, Reduction.P z j (D j.succ)) :
    (decode z).val⁻¹ 0 0 • Reduction.row 0 (D 0) +
      (∑ j : Fin 3, ((2 * Einstein.row (decode z).val⁻¹ j) • Reduction.row 0 (D j.succ) +
        Reduction.spatialAct z (D j.succ) j)) = Reduction.source z U := by
  have H := congrArg (Reduction.row 0) (restore hz he)
  rw [map_add,map_sum,Reduction.A₀_time,Reduction.row_timeRow,if_pos rfl] at H
  apply neg_injective
  simp only [neg_add,← Finset.sum_neg_distrib]
  simpa only [Reduction.A_time,neg_mul,neg_smul,sub_eq_add_neg] using H

theorem contraction (hz : z ∈ Reduction.domain)
    (he : D 0 = Reduction.B z U U - ∑ j : Fin 3, Reduction.P z j (D j.succ))
    (hm : ∀ j : Fin 3, Reduction.row j.succ (D 0) = Reduction.row 0 (D j.succ)) :
    (∑ i, ∑ j, (decode z).val⁻¹ i j • Reduction.row j (D i)) = Reduction.source z U := by
  rw [← velocity_row hz he,Fin.sum_univ_succ,Fin.sum_univ_succ,add_assoc,
    ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Fin.sum_univ_succ,← add_assoc,hm j,(Einstein.symm (decode z)).inv.apply 0 j.succ,
    ← add_smul,← two_mul]
  rfl

theorem decoded_equation (hz : z ∈ Reduction.domain)
    (he : D 0 = Reduction.B z U U - ∑ j : Fin 3, Reduction.P z j (D j.succ))
    (hm : ∀ j : Fin 3, Reduction.row j.succ (D 0) = Reduction.row 0 (D j.succ)) :
    (∑ i, ∑ j, (decode z).val⁻¹ i j • toJet (D i) j) = reducedSource (decode z) (toJet U) := by
  have H := congrArg decode (contraction hz he hm)
  simp only [map_sum,map_smul] at H
  exact H.trans ((entryEquiv 4).symm_apply_apply _)

end WaveReduction

namespace SmoothPath
open Sobolev (axis)
open Reduction (E State decode toJet)

variable {T : ℝ} {K L : Region} {G : Field E} {U : Field State} {p : Einstein.X}
    (h : SmoothPath K L T G U)
include h

theorem metric_second (hp : p ∈ openSlab T) (i j : Fin 4) :
    fderiv ℝ (fun y => Einstein.jet (metricField G) y j) p (axis i) =
      toJet (fderiv ℝ (inSpacetime U) p (axis i)) j := by
  have he : (fun y => Einstein.jet (metricField G) y j) =ᶠ[𝓝 p]
      decode ∘ Reduction.row j ∘ inSpacetime U := by
    filter_upwards [(isOpen_openSlab T).mem_nhds hp] with y hy
    rw [h.metric_jet hy]
    rfl
  have hd := (h.state_smooth.contDiffAt ((isOpen_openSlab T).mem_nhds hp)).differentiableAt (by simp)
  rw [he.fderiv_eq,(decode.hasFDerivAt.comp p
    ((Reduction.row j).hasFDerivAt.comp p hd.hasFDerivAt)).fderiv]
  rfl

theorem state_commute (hp : p ∈ openSlab T) (j : Fin 3) :
    Reduction.row j.succ (fderiv ℝ (inSpacetime U) p (axis 0)) =
      Reduction.row 0 (fderiv ℝ (inSpacetime U) p (axis j.succ)) := by
  have hg := h.metric_smooth.contDiffAt ((isOpen_openSlab T).mem_nhds hp)
  have he := hg.isSymmSndFDerivAt (by
    simp; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2) (axis 0) (axis j.succ)
  have hd := (hg.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiableAt (by simp)
  have hx (a b : Fin 4) :
      fderiv ℝ (fun y => Einstein.jet (metricField G) y b) p (axis a) =
        fderiv ℝ (fderiv ℝ (metricField G)) p (axis a) (axis b) :=
    DFunLike.congr_fun (Chart.hasFDerivAt_eval hd.hasFDerivAt (axis b)).fderiv _
  apply decode.injective
  change toJet _ j.succ = toJet _ 0
  rw [← h.metric_second hp,← h.metric_second hp,hx,hx]
  exact he

theorem state_equation (he : Solves T G U U) (hp : p ∈ openSlab T) :
    fderiv ℝ (inSpacetime U) p (axis 0) =
      Reduction.B (inSpacetime G p) (inSpacetime U p) (inSpacetime U p) -
        ∑ j : Fin 3, Reduction.P (inSpacetime G p) j
          (fderiv ℝ (inSpacetime U) p (axis j.succ)) := by
  have hd := (h.state_smooth.contDiffAt ((isOpen_openSlab T).mem_nhds hp)).differentiableAt (by simp)
  rw [inSpacetime_time hd hp (he _ (Ioo_subset_Icc_self hp) _)]
  simp only [inSpacetime_space hd]
  rfl

theorem metric_contraction (he : Solves T G U U) (hp : p ∈ openSlab T) :
    (∑ i, ∑ j, (metricField G p).val⁻¹ i j •
      fderiv ℝ (fun y => Einstein.jet (metricField G) y j) p (axis i)) =
        reducedSource (metricField G p) (Einstein.jet (metricField G) p) := by
  simp only [h.metric_second hp,h.metric_jet hp]
  exact WaveReduction.decoded_equation (D := fun i => fderiv ℝ (inSpacetime U) p (axis i))
    (z := inSpacetime G p) (U := inSpacetime U p) (L.subset (h.metric_values hp))
    (h.state_equation he hp) (h.state_commute hp)

end SmoothPath
end Curvature.Einstein.Iteration
