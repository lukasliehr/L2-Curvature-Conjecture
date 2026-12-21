import Curvature.Einstein.CanonicalSlab.Constraints.Gauss

/-!
# Vanishing of the initial gauge and its time derivative

For `st:fm029-7:canonical-slab`, the gauge vanishes identically on
the canonical leaf. The reduced equation then fixes the tangential,
mixed, and time-time entries of Ricci through gauge derivatives.
The two constraint equations force the remaining time derivatives
to vanish, pointwise wherever the constraints hold.
-/

open Filter MeasureTheory Set Module
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.CanonicalSlab
open Sobolev (axis)
open CanonicalData (g₀ g₁ sliceIn)
open Iteration (openSlab isOpen_openSlab)

variable {T : ℝ} {h k : ConstraintFields.Field} {g : X → Sym 4}

namespace Initial
variable (P : Initial T h k g)
include P

theorem gauge_zero (x : SpatialVector) (i : Fin 4) : C g i (point 0 x) = 0 := by
  have H := (canonicalPatch P.data).gauge_zero P.zero P.smooth P.data_eq (mem_univ x) i
  rw [P.patch_eq,jetWithin_eq ((isOpen_openSlab _).interior_eq.symm ▸ P.mem x)] at H
  exact H

theorem gauge_spatial (x : SpatialVector) (i : Fin 4) (j : Fin 3) :
    fderiv ℝ (C g i) (point 0 x) (axis j.succ) = 0 := by
  have hd := ((C_smooth (isOpen_openSlab T) P.solution.smooth P.solution.values i).contDiffAt
    ((isOpen_openSlab T).mem_nhds (P.mem x))).differentiableAt (by simp)
  have he : C g i ∘ point 0 = fun _ => 0 := funext fun y => P.gauge_zero y i
  have H := (hd.hasFDerivAt.comp x sliceIn.hasFDerivAt).fderiv
  rw [he,fderiv_const_apply] at H
  rw [← CanonicalData.sliceIn_axis]
  exact DFunLike.congr_fun H.symm (axis j)

theorem ricci_derivative (x : SpatialVector) (i j : Fin 4) :
    Chart.ricci (metric g) (point 0 x) (axis i) (axis j) =
      (1/2:ℝ) * (fderiv ℝ (C g j) (point 0 x) (axis i) +
        fderiv ℝ (C g i) (point 0 x) (axis j)) := by
  have H := (reduced_equation_iff (isOpen_openSlab _) P.solution.smooth P.solution.values).mpr
    P.solution.equation _ (P.mem x) i j
  simpa only [nablaC,P.gauge_zero,mul_zero,Finset.sum_const_zero,sub_zero,sub_eq_zero] using H

theorem ricci_space (x : SpatialVector) (i j : Fin 3) :
    Chart.ricci (metric g) (point 0 x) (axis i.succ) (axis j.succ) = 0 := by
  rw [P.ricci_derivative,P.gauge_spatial,P.gauge_spatial,add_zero,mul_zero]

theorem ricci_time (x : SpatialVector) :
    Chart.ricci (metric g) (point 0 x) (axis 0) (axis 0) =
      fderiv ℝ (C g 0) (point 0 x) (axis 0) := by
  rw [P.ricci_derivative]
  ring

theorem ricci_mixed (x : SpatialVector) (j : Fin 3) :
    2 * Chart.ricci (metric g) (point 0 x) (axis 0) (axis j.succ) =
      fderiv ℝ (C g j.succ) (point 0 x) (axis 0) := by
  rw [P.ricci_derivative,P.gauge_spatial]
  ring

theorem scalar_eq (x : SpatialVector) :
    Chart.scalarCurvature (metric g) (point 0 x) =
      -Chart.ricci (metric g) (point 0 x) (axis 0) (axis 0) := by
  rw [P.metric_on.scalar_eq_sum (P.mem x) (RicciCoordinates.basis 4)]
  have he : Chart.gram (metric g (point 0 x)) (RicciCoordinates.basis 4) = (g (point 0 x)).val :=
    gram_metric _ _
  have hb (i : Fin 4) : RicciCoordinates.basis 4 i = axis i := RicciCoordinates.basis_apply i
  simp only [he,P.inverse,hb,Fin.sum_univ_succ (n := 3),block_zero,block_succ,prepend_zero,
    prepend_succ,Pi.zero_apply,P.ricci_space,mul_zero,zero_mul,Finset.sum_const_zero,
    add_zero,neg_one_mul]

theorem gauge_time {x : SpatialVector} (hh : ConstraintFields.hamiltonian h k x = 0)
    (hm : ∀ j, ConstraintFields.momentum h k j x = 0) (i : Fin 4) :
    fderiv ℝ (C g i) (point 0 x) (axis 0) = 0 := by
  cases i using Fin.cases with
  | zero =>
    rw [P.hamiltonian_eq,P.scalar_eq,P.ricci_time] at hh
    linarith only [hh]
  | succ j =>
    have H := hm j
    rw [P.momentum_eq,neg_eq_zero] at H
    rw [← P.ricci_mixed,H,mul_zero]

end Initial

/-- Only the constraint values on O are used, so the conclusion also
applies pointwise on any subset of the constraint region. -/
theorem initial_gauge_on {O : Set SpatialVector} (hT : 0 < T)
    (p : ConstraintFields.Patch univ h k)
    (hg : Einstein.Solves (openSlab T) reducedSource g)
    (hd : HasData (openSlab T) g (g₀ h) (g₁ h k))
    (hv : ConstraintFields.Vacuum O h k) :
    (∀ y ∈ O, ∀ i, C g i (point 0 y) = 0) ∧
      ∀ y ∈ O, ∀ i, fderiv ℝ (C g i) (point 0 y) (axis 0) = 0 := by
  let P : Initial T h k g := ⟨hT,p,hg,hd⟩
  exact ⟨fun y _ => P.gauge_zero y,fun y hy => P.gauge_time (hv y hy).1 (hv y hy).2⟩

theorem initial_gauge {O : Set SpatialVector} (hT : 0 < T)
    (p : ConstraintFields.Patch univ h k)
    (hg : Einstein.Solves (openSlab T) reducedSource g)
    (hd : HasData (openSlab T) g (g₀ h) (g₁ h k))
    (_hO : IsOpen O) (hv : ConstraintFields.Vacuum O h k) :
    (∀ y ∈ O, ∀ i, C g i (point 0 y) = 0) ∧
      ∀ y ∈ O, ∀ i, fderiv ℝ (C g i) (point 0 y) (axis 0) = 0 :=
  initial_gauge_on hT p hg hd hv

end Curvature.Einstein.CanonicalSlab
