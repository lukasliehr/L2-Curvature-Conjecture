import Curvature.Coulomb.Data.AccelerationSource
import Curvature.Coulomb.Data.Rotation
import Curvature.Terminal.FrameCover.Local

/-!
# The Coulomb condition on the leaves of a normal product

Part of the proof of `st:fd198-2:fermi-window`. For spatial fields `E_i` on a normal product the
entries `g(D_{E_i} E_l,E_j)` are those of the rotational one-form `A^rot` of the leaves. If the
fields are orthonormal, `∇_{E_i}E_i = ∑_m (A_i)_{mi} E_m` on each leaf, so the sum
`∑_i (E_i(A^rot(E_i)) - ∑_m (A_i)_{mi} A^rot(E_m))` in (S4) is the trace of the covariant derivative
of `A^rot`.
-/

open Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.FermiWindow

open Coulomb (Frame cov cov_matrix rotational rotational_apply rotational_smooth traceForm)
open Coulomb.Leaf (rotation rotation_eq slab_mem symbols)
open Harmonic (X)
open Optical
open Optical.NormalData (Event)

local notation "S₃" => 𝓘(ℝ,X)

variable {J : Time.Domain} (P : SlabMetric J) {E : Fin 3 → Event → X}
    (hE : ∀ j, Slab.Smooth J.carrier (E j)) (r : J) (x : X)

include hE

/-- On the leaves the entries of the frame are the values of the rotational one-form. -/
theorem entry_rotation (i j l : Fin 3) : spatialEntry P E i j l (r.val,x) =
    rotation P E r.val x ![E i (r.val,x)] j l := by
  rw [spatialEntry,Coulomb.Leaf.cov_spatial P r x (hE l),map_sub,map_smul,_root_.sub_apply,
    _root_.smul_apply,P.T_pair (slab_mem P r x),P.metric_apply,rotation_eq]
  simp only [mul_zero,zero_add,neg_zero,smul_zero,sub_zero]
  rfl

/-- The entries of a smooth spatial frame are smooth up to the time faces. -/
theorem entry_slab (i j l : Fin 3) : Slab.Smooth J.carrier (spatialEntry P E i j l) := by
  have hd : Slab.Smooth J.carrier fun z : Event => fderiv ℝ (fun y => E l (z.1,y)) z.2 :=
    Coulomb.slab_clm fun u => Coulomb.slab_spatial (hE l) u
  have hs : Slab.Smooth J.carrier fun z : Event => symbols P z.1 z.2 :=
    Coulomb.slab_clm fun u => Coulomb.Leaf.symbols_slab P u
  have h : Slab.Smooth J.carrier fun z : Event => P.h z (fderiv ℝ (fun y => E l (z.1,y)) z.2 (E i z)
      + symbols P z.1 z.2 (E i z) (E l z)) (E j z) :=
    Coulomb.slab_apply (Coulomb.slab_apply P.smooth_h (Coulomb.slab_add
      (Coulomb.slab_apply hd (hE i)) (Coulomb.slab_apply (Coulomb.slab_apply hs (hE i)) (hE l))))
      (hE j)
  intro z hz
  refine (h z hz).congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ((entry_rotation P hE ⟨y.1,hy.1⟩ y.2 i j l).trans
    (Coulomb.Leaf.rotation_apply P ⟨y.1,hy.1⟩ y.2 hE _ j l)).symm

/-- For an orthonormal spatial frame the sum in (S4) is the trace of the covariant derivative of the
rotational one-form. -/
theorem coulombSum_trace (hF : Frame (Coulomb.Leaf.metric P r) fun i y => E i (r.val,y))
    (j l : Fin 3) : coulombSum P E j l (r.val,x) =
      traceForm (Coulomb.Leaf.riemannian P r)
        (cov (Coulomb.Leaf.riemannian P r).toSmoothMetric (rotation P E r.val)) x j l := by
  have hg := Coulomb.Leaf.riemannian P r
  have hA : Coulomb.Smooth (rotation P E r.val) := by
    rw [rotation_eq]
    exact rotational_smooth hg hF
  rw [traceForm,Sequence.Bundle.trace_apply hg (hF.ortho x),Matrix.sum_apply,coulombSum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : (Fin.cons (hF.basis x i) (Fin.cons (hF.basis x i) Fin.elim0) :
      Fin 2 → TangentSpace S₃ x) = ![E i (r.val,x),E i (r.val,x)] := by
    rw [hF.basis_apply]
    funext k
    fin_cases k <;> rfl
  rw [hv]
  refine Eq.trans ?_ (cov_matrix hg hA (hF.smooth i) x (E i (r.val,x)) j l).symm
  refine congrArg₂ (· - ·) ?_ ?_
  · refine (SlabMetric.space_derivative (entry_slab P hE i j l) (slab_mem P r x)
      (E i (r.val,x))).symm.trans ?_
    rw [mvfderiv,mfderiv_eq_fderiv]
    exact congrArg (fun f : X → ℝ => fderiv ℝ f x (E i (r.val,x)))
      (funext fun y => entry_rotation P hE r y i j l)
  · let w : X := hg.toSmoothMetric.vectorDerivative (fun y => E i (r.val,y)) x (E i (r.val,x))
    have hw : w = ∑ m, P.h (r.val,x) w (E m (r.val,x)) • E m (r.val,x) := hF.expand x w
    let L : X →L[ℝ] X := hg.toSmoothMetric.vectorDerivative (fun y => E l (r.val,y)) x
    have he (v : X) : rotation P E r.val x ![v] j l = P.h (r.val,x) (L v) (E j (r.val,x)) := by
      rw [rotation_eq]
      rfl
    have hs : P.h (r.val,x) (L w) (E j (r.val,x)) = ∑ m, P.h (r.val,x) w (E m (r.val,x)) *
        P.h (r.val,x) (L (E m (r.val,x))) (E j (r.val,x)) := by
      conv_lhs => rw [hw]
      simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
    refine Eq.trans ?_ ((he w).trans hs).symm
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [entry_rotation P hE r x i m i,entry_rotation P hE r x m j l,he,rotation_eq]
    rfl

end Curvature.Terminal.FermiWindow
