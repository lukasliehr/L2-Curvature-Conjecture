import Curvature.Einstein.BottomConstraints.Basic
import Curvature.Hypersurface.Contractions

/-!
# Signed Gauss and Codazzi in the coordinate constraint convention

For `st:fd029-7:bottom-constraints` work on any open slice of a
local metric extension. Only the values of the second form on this
slice are prescribed, including when differentiating its trace.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Einstein.BottomConstraints

open Sobolev (axis)
open ConstraintFields (hamiltonian momentum)

variable {S : Hypersurface.Slice SpatialVector X} {h k : ConstraintFields.Field}
    {x : SpatialVector}

private theorem mean_eq (p : ConstraintFields.Patch S.U h k)
    (hh : S.h = RicciCoordinates.field h) (hk : EqOn S.b (RicciCoordinates.field k) S.U) :
    EqOn S.mean (ConstraintFields.trace h k) S.U := by
  intro y hy
  rw [p.trace_eq hy,Hypersurface.Slice.mean,Hypersurface.Slice.shape,hh,hk hy]
  rfl

private theorem normSq_eq (hh : S.h = RicciCoordinates.field h)
    (hk : EqOn S.b (RicciCoordinates.field k) S.U) (hx : x ∈ S.U) :
    S.normSq x = ConstraintFields.normSq h k x := by
  rw [S.normSq_coordinates (RicciCoordinates.basis 3) hx,ConstraintFields.normSq]
  simp only [hh,hk hx,RicciCoordinates.field,RicciCoordinates.gram_form,
    RicciCoordinates.basis_apply,RicciCoordinates.form_axis]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

private theorem divergence_eq (p : ConstraintFields.Patch S.U h k)
    (hh : S.h = RicciCoordinates.field h) (hk : EqOn S.b (RicciCoordinates.field k) S.U)
    (hx : x ∈ S.U) (j : Fin 3) :
    S.divergence x (axis j) = ConstraintFields.divergence h k j x := by
  have hn := p.openSet.mem_nhds hx
  have hd := ((RicciCoordinates.field_regular p.smooth_second).contDiffAt hn).differentiableAt
    (by simp)
  have hdb (u v w : SpatialVector) : S.db x u v w =
      Chart.formD (RicciCoordinates.field h) (RicciCoordinates.field k) x u v w := by
    rw [Hypersurface.Slice.db,hh,(hk.eventuallyEq_of_mem hn).fderiv_eq (𝕜 := ℝ),
      hk hx,Chart.formD_apply hd,sub_sub]
  have hgram : Chart.gram (S.h x) (RicciCoordinates.basis 3) = h x := by
    rw [hh]
    exact RicciCoordinates.gram_form _
  rw [S.divergence_coordinates (RicciCoordinates.basis 3) hx,p.divergence_eq hx j]
  simp only [hdb,hgram,RicciCoordinates.basis_apply]
  rfl

/-- On a spacelike slice the momentum contraction differentiates the
mean curvature, without assuming that the slice is maximal. -/
theorem slice_constraints (p : ConstraintFields.Patch S.U h k) (hs : S.ε = -1)
    (hh : S.h = RicciCoordinates.field h) (hk : EqOn S.b (RicciCoordinates.field k) S.U)
    (hx : x ∈ S.U) (hv : Chart.ricci S.g (S.L x) = 0) :
    hamiltonian h k x = 0 ∧ ∀ j, momentum h k j x = 0 := by
  have hm := mean_eq p hh hk
  constructor
  · have H := S.signed_scalar hx
    rw [hs,hh,hm hx,normSq_eq hh hk hx,hv] at H
    have hsc : Chart.scalarCurvature S.g (S.L x) = 0 := by
      simp [Chart.scalarCurvature,hv]
    rw [hsc,zero_apply,zero_apply] at H
    rw [hamiltonian,p.scalar_eq hx]
    linarith only [H]
  · intro j
    obtain ⟨b,hb⟩ := exists_ortho_frame (B := (S.h x).toBilinForm)
      (S.metric.symm x hx) (S.positive x hx) rfl
    have H := S.momentum hx b hb (axis j)
    rw [divergence_eq p hh hk hx,(hm.eventuallyEq_of_mem (p.openSet.mem_nhds hx)).fderiv_eq
      (𝕜 := ℝ),hv,zero_apply,zero_apply,mul_zero] at H
    exact H

end Curvature.Einstein.BottomConstraints
