import Curvature.Optical.Massive.EnergySpace.Data

/-!
# The recovered covector is constrained

Spatial parallelism is applied to constant lists, then the
constant matrix commutes with the distributional derivative.
The resulting fixed-space statement also holds after the
direction index is read in the orthonormal frame.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Distributions Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class axis Gradient testD HasWeakDeriv)
open Heat.Parameter (Time)

variable {s C₀ h η K : ℝ} {ι : Type*} [Fintype ι] {p q : ι → ℕ}
    (F : Family C₀ h η s) (R : F.Bundle p q)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem derivative_const (L : Leaf K) (x : X) (i : Fin 2) (u : Ambient p q) :
    derivative L p q (fun _ => u) x (axis i) = -sumMatrix p q L x u i := by
  apply PiLp.ext
  intro a
  rw [derivative_apply,Leaf.derivative_apply,fderiv_const_apply,zero_apply,zero_sub]
  rfl

theorem commute (hc : constant F R) (z : Base) (u : Ambient p q) (i : Fin 2) :
    let P := (R (clock F 0)).P 0
    (listShift F p q).B z (P u) i = P ((listShift F p q).B z u i) := by
  let t := clock F z.1
  have hh := (R t).parallel (fun _ => u) contDiff_const z.2 (axis i)
  simp only [hc t,derivative_const,map_neg,neg_inj] at hh
  exact hh

theorem covariant_fixed {v : Base → Ambient p q} {w : Base → Gradient 2 (Ambient p q)}
    (hc : constant F R) (hf : fixed F R v) (hw : (listShift F p q).Weak v w) :
    ∀ᵐ z ∂slab s, ∀ i, (R (clock F 0)).P 0 (w z i) = w z i := by
  let P := (R (clock F 0)).P 0
  refine ae_all_iff.mpr fun i => ?_
  have he : P ∘ v =ᵐ[volume.restrict (openSlab s : Set Base)] v := by
    rw [← Sharp.slab_open]
    exact hf
  have hh := ((hw i).postcomp P).eq_of_source (hw i) he
  rw [← Sharp.slab_open] at hh
  filter_upwards [hh,hf] with z hz hv
  change P (v z) = v z at hv
  have ha : P ((listShift F p q).B z (v z) i) = (listShift F p q).B z (v z) i :=
    (commute F R hc z (v z) i).symm.trans (congrArg (fun x => (listShift F p q).B z x i) hv)
  simp only [Function.comp_apply,PiLp.add_apply,Shift.apply,map_add,ha,add_left_inj] at hz
  exact hz

theorem frame_fixed {w : Base → Gradient 2 (Ambient p q)} (hc : constant F R)
    (hw : ∀ᵐ z ∂slab s, ∀ i, (R (clock F 0)).P 0 (w z i) = w z i) :
    ∀ᵐ z ∂slab s, ∀ i, frame F w z i ∈ (R (clock F z.1)).fibre z.2 := by
  filter_upwards [hw] with z hz
  intro i
  rw [Projection.mem,hc]
  change (R (clock F 0)).P 0 (∑ j, F.e z.1 z.2 i j • w z j) =
    ∑ j, F.e z.1 z.2 i j • w z j
  simp only [map_sum,map_smul,hz]

end Curvature.Optical.Massive.EnergySpace
