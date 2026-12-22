import Curvature.Optical.Planar.Transition

/-!
# Parallel component formulas on a planar slab

Both the forward and the reverse transition matrices have derivatives
within the prescribed interval. Applying their mixed slot action gives
the time derivative of each component, including the scalar case.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar.Geometry

open Sharp (X slab xt)
open Sharp.Frame (SlabField Basis₂ Slab Smooth frameLength densityBound basis Word components
  components_apply components_append words TimeConnection)
open Sharp.Frame.Spatial (array)
open Sharp.Frame.SlabField (vector coordinate)
open Tensor (transition transition_id transition_comp transition_inv frameMatrix)
open Heat.Plane (Comparable)

variable {K T t : ℝ} (A : Geometry K T) {p q : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem smooth_entry {F : SlabField p q} (hf : Smooth T F) (I : Word p) (J : Word q) :
    ContDiffOn ℝ ∞ (fun z : Base => Tensor.components (A.e z.1 z.2) p q (F z) (I,J))
      (strip T) := by
  simp_rw [fun z : Base => Tensor.components_transition basis (A.e z.1 z.2) (F z) I J]
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  exact ((contDiffOn_prod fun _ _ => A.smooth_dual _ _).mul
    (contDiffOn_prod fun _ _ => A.smooth_transition _ _)).mul (hf _ _)

theorem smooth_entries {F : SlabField p q} (hf : Smooth T F) :
    ContDiffOn ℝ ∞ (A.entries F) (strip T) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Word (p+q) => ℝ)).symm
  have hc : ContDiffOn ℝ ∞ (fun z : Base => (A.entries F z).ofLp) (strip T) :=
    contDiffOn_pi.mpr fun w => A.smooth_entry hf ((words p q).symm w).1 ((words p q).symm w).2
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn hc

theorem entry_time {F : SlabField p q} (hf : Smooth T F)
    (ht : t ∈ Icc 0 T) (x : X) (I : Word p) (J : Word q) :
    HasDerivWithinAt (fun r => Tensor.components (A.e r x) p q (F (r,x)) (I,J))
      (Tensor.components (A.e t x) p q (A.Dt F (t,x)) (I,J)) (Icc 0 T) t := by
  let D := Matrix.of fun i j =>
    derivWithin (fun r => Tensor.components basis p q (F (r,x)) (i,j)) (Icc 0 T) t
  have hd : Variation (Icc 0 T) t (fun r => array basis (F (r,x))) D :=
    fun i j => time_derivative (hf i j) ht x
  have h := Variation.parallel (A.dual_transition ht x) (A.basis_transition ht x) hd I J
  have he (r : ℝ) (U : Tensor X p q) :
      Tensor.components (A.e r x) p q U (I,J) =
        Tensor.act (transition basis (A.e r x)) (transition (A.e r x) basis)
          (array basis U) I J := by
    rw [Tensor.act_apply,Tensor.components_transition basis]
    rfl
  have hc : array basis (A.Dt F (t,x)) =
      Tensor.covar (frameMatrix basis (A.B (t,x))) (array basis (F (t,x))) D := by
    ext i j
    rw [array,Matrix.of_apply,Dt,SectionCurl.Dt,LinearEquiv.apply_symm_apply]
  rw [he t (A.Dt F (t,x)),hc]
  exact h.congr (fun _ _ => he _ _) (he _ _)

theorem components_time {F : SlabField p q} (hf : Smooth T F)
    (ht : t ∈ Icc 0 T) (x : X) :
    HasDerivWithinAt (fun r => A.entries F (r,x)) (A.entries (A.Dt F) (t,x)) (Icc 0 T) t := by
  have hd : HasDerivWithinAt (fun r => (A.entries F (r,x)).ofLp)
      (A.entries (A.Dt F) (t,x)).ofLp (Icc 0 T) t :=
    hasDerivWithinAt_pi.mpr fun w => A.entry_time hf ht x ((words p q).symm w).1
      ((words p q).symm w).2
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Word (p+q) => ℝ)).symm
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hd

end Curvature.Optical.Planar.Geometry
