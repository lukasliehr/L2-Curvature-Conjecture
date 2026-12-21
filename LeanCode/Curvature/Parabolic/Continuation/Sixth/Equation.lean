import Curvature.Parabolic.Continuation.Sixth.Laplace
import Curvature.Parabolic.Continuation.Ordered
import Curvature.Parabolic.Continuation.Sobolev.Integer
import Curvature.Parabolic.Continuation.Sobolev.Jets

/-!
# Identifying the forcing for an actual graph

In `sc:paracont:continuation` evaluation of the H⁶ velocity gives
the time derivative at each spatial point. Use the same closed
time interval for the path derivative and the graph equation.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Sixth
open Sobolev (Hs axis classicalGradient)
open Graph (Plane Field slope hessian)
local notation "rep" => Hs.realRepresentative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {a b t : ℝ} {S : WithTop ℝ} {g k : Field} (u : Solution g k a S)

def slice (t : ℝ) (x : Plane) := u.r (t,x)

theorem slice_smooth (ht : t ∈ domain a S) : ContDiff ℝ ∞ (slice u t) :=
  u.path.slice_smooth ht

theorem gradient (ht : t ∈ domain a S) (y : Plane) :
    classicalGradient (slice u t) y = slope u.r (t,y) :=
  PiLp.ext fun i => ((slice_smooth u ht).differentiable (by simp) y).lineDeriv_eq_fderiv.symm

theorem slope_eq (ht : t ∈ domain a S) (y : Plane) :
    classicalGradient (slice u t) y = slope u.f (t,y) := by
  rw [gradient u ht,← slope_remainder u.f,path_remainder]

private theorem hess (ht : t ∈ domain a S) (y : Plane) (i j : Fin 2) :
    hessian u.r (t,y) i j =
      fderiv ℝ (fun x => fderiv ℝ (slice u t) x (axis j)) y (axis i) := by
  have he : (fun x => Graph.spatial j u.r (t,x)) =
      (fun x => fderiv ℝ (slice u t) x (axis j)) :=
    funext fun x => (congrArg (fun p : Plane => p j) (gradient u ht x)).symm
  change lineDeriv ℝ (fun x => Graph.spatial j u.r (t,x)) y (axis i) = _
  rw [he]
  have hh := (EuclideanSpace.proj j).contDiff.comp (Ordered.gradient_smooth (slice_smooth u ht))
  exact (hh.differentiable (by simp) y).lineDeriv_eq_fderiv

private theorem hess_gradient (ht : t ∈ domain a S) (y : Plane) (i j : Fin 2) :
    fderiv ℝ (classicalGradient (slice u t)) y (axis i) j = hessian u.r (t,y) i j := by
  rw [hess u ht]
  exact Ordered.project (EuclideanSpace.proj j)
    (Ordered.gradient_smooth (slice_smooth u ht)) y i

theorem remainder_eq (ht : t ∈ domain a S) (y : Plane) :
    remainderRhs g k u.r (t,y) - rep (lap (u.path.order 7 t)) y =
      ForcingFive.F g k t (slice u t) y := by
  have he : rep (u.path.order 7 t) = slice u t := (u.path.remainder_eq (by decide) ht).symm
  rw [lap_value,he]
  have htrace : (∑ i : Fin 2, fderiv ℝ (fun x => fderiv ℝ (slice u t) x (axis i)) y
      (axis i)) = ∑ i : Fin 2, hessian u.r (t,y) i i :=
    Finset.sum_congr rfl fun i _ => (hess u ht y i i).symm
  rw [htrace]
  simp only [remainderRhs,ForcingFive.F,hess_gradient u ht,gradient u ht,A₀,Matrix.sub_apply,
    Fin.sum_univ_two,Matrix.one_apply,slice]
  simp
  ring

theorem velocity_value (hab : a < b) (hb : Icc a b ⊆ domain a S)
    (ht : t ∈ Icc a b) {v : H 6} (hv : HasDerivWithinAt (u.path.order 6) v (Icc a b) t)
    (y : Plane) : rep v y = remainderRhs g k u.r (t,y) := by
  let L := Translation.evaluate (by norm_num : (1:ℝ) < 6) y
  have he : EqOn (fun s => u.r (s,y)) (L ∘ u.path.order 6) (Icc a b) :=
    fun _ hs => congrFun (u.path.remainder_eq (by decide : 2 ≤ 6) (hb hs)) y
  have hd := (L.hasFDerivAt.comp_hasDerivWithinAt t hv).congr_of_mem he ht
  have hu := uniqueDiffOn_Icc hab t ht
  exact (hd.derivWithin hu).symm.trans
    (((u.remainder_derivative (hb ht) y).mono hb).derivWithin hu)

theorem forcing_represents (hab : a < b) (hb : Icc a b ⊆ domain a S)
    (ht : t ∈ Icc a b) {v : H 6} (hv : HasDerivWithinAt (u.path.order 6) v (Icc a b) t) :
    Represents 5 (ForcingFive.F g k t (slice u t)) (down v - lap (u.path.order 7 t)) := by
  refine (Hs.realRepresentative_ae (by norm_num) _ (Nat.cast_nonneg 5)).symm.trans
    (.of_forall fun y => ?_)
  rw [← remainder_eq u (hb ht),← velocity_value u hab hb ht hv]
  have hd : rep (down v) = rep v := realLower_value (by norm_num) _ _
  rw [← hd]
  exact map_sub (Translation.evaluate (by norm_num : (1:ℝ) < 5) y) _ _

end Curvature.Parabolic.Continuation.Sixth
