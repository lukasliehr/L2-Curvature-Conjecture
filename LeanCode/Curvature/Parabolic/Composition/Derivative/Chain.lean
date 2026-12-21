import Curvature.Parabolic.Composition.Derivative

/-!
# Chain rule after spatial evaluation

Expand the differential of the finite-dimensional coefficient on the
two summands of the variation, including the derivative of the
subtracted constant in the parameter directions. This formula applies
unchanged when the parameter domain has dimension zero.
-/

open Set Filter MeasureTheory Metric
open scoped Real ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Composition.Derivative
open Sobolev (Domain Hs)
open Sobolev.Product (H4 four_gt contraction contraction_apply contraction_le C244)
local notation "rep" => Hs.realRepresentative

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
open Sobolev (axis)

variable {d : ℕ}

private theorem split (L M : (Domain d × X × Z) →L[ℝ] ℝ) (u : Domain d) (v : Z) :
    L (u,0,v) - M (u,0) =
      (∑ i, (L (axis i,0) - M (axis i,0)) * u i) + ∑ j, L (0,0,axis j) * v j := by
  have ha (J : (Domain d × X × Z) →L[ℝ] ℝ) :
      J (u,0) = ∑ i, J (axis i,0) * u i := by
    let T := J.comp (ContinuousLinearMap.inl ℝ (Domain d) (X × Z))
    have he := congrArg T (Sobolev.sum_coord_axis u)
    simp only [map_sum,map_smul,smul_eq_mul] at he
    exact he.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have hb : L (0,0,v) = ∑ j, L (0,0,axis j) * v j := by
    let T := (L.comp (ContinuousLinearMap.inr ℝ (Domain d) (X × Z))).comp
      (ContinuousLinearMap.inr ℝ X Z)
    have he := congrArg T (Sobolev.sum_coord_axis v)
    simp only [map_sum,map_smul,smul_eq_mul] at he
    exact he.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [show (u,(0:X),v) = (u,(0:X × Z)) + (0,0,v) by simp,map_add,ha L,hb,ha M]
  simp only [sub_mul,Finset.sum_sub_distrib]
  abel

theorem evaluated {G : Domain d → X × Z → ℝ} {a : Fin d → H4 ℝ}
    {b : Fin 3 → H4 ℝ} {c : Fin 3 → ℝ}
    {z : Domain d × H4 Z} {x y₁ : X} {L M : (Domain d × X × Z) →L[ℝ] ℝ}
    (hu : HasFDerivAt (Function.uncurry G) L (z.1,x,rep z.2 x))
    (hv : HasFDerivAt (Function.uncurry G) M (z.1,y₁,0))
    (ha : ∀ i, rep (a i) x = L (axis i,0) - M (axis i,0))
    (hb : ∀ j, rep (b j) x + c j = L (0,0,axis j)) :
    HasFDerivAt (fun w : Domain d × H4 Z => G w.1 (x,rep w.2 x) - G w.1 (y₁,0))
      ((eval x).comp (field a b c)) z := by
  let J := ContinuousLinearMap.fst ℝ (Domain d) (H4 Z)
  let K := (eval (E := Z) x).comp (ContinuousLinearMap.snd ℝ (Domain d) (H4 Z))
  let T := J.prod ((0 : (Domain d × H4 Z) →L[ℝ] X).prod K)
  let S := J.prod (0 : (Domain d × H4 Z) →L[ℝ] X × Z)
  have ht : HasFDerivAt (fun w : Domain d × H4 Z => (w.1,x,rep w.2 x)) T z :=
    J.hasFDerivAt.prodMk ((hasFDerivAt_const x z).prodMk K.hasFDerivAt)
  have hs : HasFDerivAt (fun w : Domain d × H4 Z => (w.1,y₁,(0:Z))) S z :=
    J.hasFDerivAt.prodMk (hasFDerivAt_const (y₁,(0:Z)) z)
  have he : L.comp T - M.comp S = (eval x).comp (field a b c) := by
    apply ContinuousLinearMap.ext
    intro v
    change L (v.1,0,rep v.2 x) - M (v.1,0) = rep (field a b c v) x
    rw [value,split]
    simp_rw [ha,hb]
  rw [← he]
  exact (hu.comp z ht).sub (hv.comp z hs)

end Curvature.Parabolic.Composition.Derivative
