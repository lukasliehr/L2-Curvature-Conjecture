import Curvature.Optical.Bootstrap.Resolvent.Optical.Fields
import Curvature.Optical.Bootstrap.Defect
import Curvature.Optical.Massive.Commutator.Parallel
import Curvature.Optical.Massive.EnergySpace.Face.Rows

/-!
# The trace gradient in the slab pivot

In `st:fd112-2:shear`, identify the smooth one-form with the
derivative of the rank-zero trace list. Uniqueness of the weak
gradient transfers the geometric energy bound to these very rows.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Resolvent

open Sharp (X Cutoff slab)
open Sharp.Frame (ListSpace Word SlabField Smooth)
open Heat (Profiles)
open Massive.FaceTraces.Inputs (grad row)
open Massive.EnergySpace (Leaves)
open Massive.Commutator (list_smooth)

variable {s K₀ h η : ℝ} {C : Cutoff} {p : Profiles} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem classical_gradient_mem {r : ℕ} {u : PlaneEvent → ListSpace r}
    (hu : ContDiffOn ℝ ∞ u (Planar.strip s)) (he : A.setting.energy u < ⊤) :
    MemLp (grad A.setting u) 2 (slab s) := by
  obtain ⟨v,_⟩ := A.setting.energy_finite.mp he
  exact v.space_mem.ae_eq (Massive.EnergySpace.Face.space_unique (Leaves.ofFace A.massive) hu v)

theorem scalar_entry (a : PlaneEvent → ℝ) (z : PlaneEvent) :
    A.setting.list (scalarField a) z Fin.elim0 = a z := by
  rw [Hodge.Setting.list,Sharp.Frame.components_apply,Tensor.scalar_component,
    scalarField,LinearEquiv.apply_symm_apply]

theorem w_entry {z : PlaneEvent} (hz : z ∈ Planar.strip s) (i : Word 1) :
    grad A.setting (A.setting.list (scalarField A.tau)) z (i 0) Fin.elim0 =
      A.setting.list A.w z i := by
  let f (x : X) := A.setting.list (scalarField A.tau) (z.1,x)
  let T : ListSpace 0 →L[ℝ] ℝ := EuclideanSpace.proj Fin.elim0
  have hf : ContDiff ℝ ∞ f := CutTrace.smooth_slice
    (list_smooth A.setting (Low.scalar_smooth A.setting.τ_smooth)) hz.1
  have ht : T ∘ f = fun x => A.tau (z.1,x) := funext fun _ => scalar_entry A _ _
  have hd := (T.hasFDerivAt.comp z.2
    (hf.differentiable (by simp) z.2).hasFDerivAt).fderiv
  rw [ht] at hd
  change row A.setting (A.setting.list (scalarField A.tau)) (i 0) z Fin.elim0 = _
  letI : IsEmpty (Fin (0+0)) := inferInstanceAs (IsEmpty (Fin 0))
  rw [row,PiLp.sub_apply,Hodge.Components.action_apply,Finset.sum_of_isEmpty,sub_zero,
    Hodge.Setting.list,Defect.one]
  change T (fderiv ℝ f z.2 (A.setting.e z.1 z.2 (i 0))) =
    Tensor.oneFormEquiv X (BroadFace.Chart.dP A.tau z) (A.setting.e z.1 z.2 (i 0))
  rw [BroadFace.Chart.dP_apply,hd,ContinuousLinearMap.comp_apply]

theorem w_mem : MemLp (A.setting.list A.w) 2 (slab s) := by
  have hm := classical_gradient_mem A
    (list_smooth A.setting (Low.scalar_smooth A.setting.τ_smooth))
    (A.tau_energy.trans_lt ENNReal.ofReal_lt_top)
  refine memLp_piLp_iff.mpr fun i => ?_
  exact (memLp_piLp_iff.mp (memLp_piLp_iff.mp hm (i 0)) Fin.elim0).ae_eq
    ((RaySup.mem_strip s).mono fun _ hz => w_entry A hz i)

end Curvature.Optical.Bootstrap.Resolvent
