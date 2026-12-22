import Curvature.Optical.Planar.Matrix
import Curvature.Optical.Planar.Basic

/-!
# Time derivatives of the parallel basis and its dual

Derive the inverse transition rule by differentiating the identity
matrix. Metric compatibility and orthonormality give smoothness of the
dual transition in the entire closed slab.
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

theorem time_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Base → V} (hf : ContDiffOn ℝ ∞ f (strip T)) (ht : t ∈ Icc 0 T) (x : X) :
    HasDerivWithinAt (fun r => f (r,x))
      (derivWithin (fun r => f (r,x)) (Icc 0 T) t) (Icc 0 T) t := by
  have hc : ContDiffOn ℝ ∞ (fun r => f (r,x)) (Icc 0 T) :=
    hf.comp (f := fun r => (r,x)) (contDiffOn_id.prodMk contDiffOn_const) fun _ hh => ⟨hh,trivial⟩
  exact (hc.differentiableOn (by simp) _ ht).hasDerivWithinAt

theorem basis_time (ht : t ∈ Icc 0 T) (x : X) (i : Fin 2) :
    HasDerivWithinAt (fun r => A.e r x i) (-A.B (t,x) (A.e t x i)) (Icc 0 T) t := by
  have hd := time_derivative (A.smooth i) ht x
  have he := ParallelFrame.dt_vector (u := fun y => A.e y.1 y.2 i) (x := x)
    A.time.1 ht A.B hd
  rw [A.parallel _ (show (t,x) ∈ strip T from ⟨ht,trivial⟩),map_zero] at he
  exact hd.congr_deriv (eq_neg_of_add_eq_zero_left he.symm)

theorem basis_transition (ht : t ∈ Icc 0 T) (x : X) :
    Variation (Icc 0 T) t (fun r => transition (A.e r x) basis)
      (-(frameMatrix basis (A.B (t,x)) * transition (A.e t x) basis)) := by
  intro i j
  have hd := (basis.dualBasis i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _
    (A.basis_time ht x j)
  refine hd.congr_deriv ?_
  change basis.dualBasis i (-A.B (t,x) (A.e t x j)) = _
  rw [map_neg,Matrix.neg_apply,Matrix.mul_apply]
  simp only [Tensor.frameMatrix_apply,Tensor.transition_apply]
  exact congrArg Neg.neg (Tensor.evaluation_sum basis
    ((basis.dualBasis i).comp (A.B (t,x)).toLinearMap) (A.e t x j)).symm

theorem dual_apply (ht : t ∈ Icc 0 T) (x : X) (i : Fin 2) (u : X) :
    (A.e t x).dualBasis i u = (A.P t).g x u (A.e t x i) := by
  have he : Observer.OrthoFrame ((A.P t).g x).toBilinForm (A.e t x) := A.ortho t ht x
  rw [Basis.dualBasis_apply]
  exact (he.coord u i).symm

theorem smooth_transition (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : Base => transition (A.e z.1 z.2) basis i j) (strip T) :=
  (basis.dualBasis i).toContinuousLinearMap.contDiff.comp_contDiffOn (A.smooth j)

theorem smooth_dual (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : Base => transition basis (A.e z.1 z.2) i j) (strip T) := by
  refine ((A.metric.clm_apply (contDiffOn_const (c := basis j))).clm_apply (A.smooth i)).congr ?_
  exact fun z hz => A.dual_apply hz.1 _ _ _

theorem dual_transition (ht : t ∈ Icc 0 T) (x : X) :
    Variation (Icc 0 T) t (fun r => transition basis (A.e r x))
      (transition basis (A.e t x) * frameMatrix basis (A.B (t,x))) := by
  let M := fun r => transition basis (A.e r x)
  let N := fun r => transition (A.e r x) basis
  let G := frameMatrix basis (A.B (t,x))
  let D := Matrix.of fun i j => derivWithin (fun r => M r i j) (Icc 0 T) t
  have hd : Variation (Icc 0 T) t M D := fun i j => time_derivative (A.smooth_dual i j) ht x
  have hn : Variation (Icc 0 T) t N (-(G * N t)) := A.basis_transition ht x
  have hi (r) : M r * N r = 1 := (transition_inv _ _).2
  have hh : D * N t + M t * -(G * N t) = 0 := by
    ext i j
    have H := hd.mul hn i j
    simp only [hi] at H
    have hu := uniqueDiffOn_Icc A.time.1 _ ht
    exact (H.derivWithin hu).symm.trans ((hasDerivWithinAt_const t (Icc 0 T)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).derivWithin hu)
  have he := congrArg (· * M t) hh
  have hN : N t * M t = 1 := (transition_inv _ _).1
  simp only [Matrix.mul_neg,Matrix.add_mul,Matrix.neg_mul,Matrix.mul_assoc,hN,
    Matrix.mul_one,Matrix.zero_mul] at he
  have hd' : D = M t * G := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using he)
  rw [hd'] at hd
  exact hd

end Curvature.Optical.Planar.Geometry
