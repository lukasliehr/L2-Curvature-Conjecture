import Curvature.Initial.Continuity.Transport.Algebra

/-!
# First and second derivatives after changing horizontal axes

For Lemma 53.30 (`st:fd067-2:transport`), differentiate each
spatial slice separately. The formulas include the first time and
need no ambient time derivative.
-/

open Filter MeasureTheory Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Transport
open Parabolic
open Parabolic.Graph (Field Label Plane Ambient spatial slope hessian)
open Sobolev (Domain axis)
open RicciCoordinates (Mat form)
open Rotation (block block_apply block_orthogonal)

local notation "op" => euclideanOperator

def height (P : Mat 2) (f : Label → ℝ) (w : Label) := f (w.1,op P w.2)

variable {s : ℝ} {J : Set ℝ} {f : Label → ℝ}

theorem first (P : Mat 2) (h : ContDiff ℝ 1 (fun y => f (s,y))) (y : Plane) (i : Fin 2) :
    spatial i (height P f) (s,y) = ∑ j, P j i * spatial j f (s,op P y) := by
  let d := fderiv ℝ (fun x => f (s,x)) (op P y)
  have he (j) : spatial j f (s,op P y) = d (axis j) :=
    ((h.differentiable one_ne_zero _).hasFDerivAt.hasLineDerivAt _).lineDeriv
  have hh : spatial i (height P f) (s,y) = d (op P (axis i)) :=
    (((h.differentiable one_ne_zero _).hasFDerivAt.comp y
      (op P).hasFDerivAt).hasLineDerivAt (axis i)).lineDeriv
  rw [hh,column_sum]
  simp only [map_sum,map_smul,smul_eq_mul,he]

theorem gradient (P : Mat 2) (hf : Graph.SpatialRegular J f) (hs : s ∈ J) (y : Plane) :
    slope (height P f) (s,y) = op Pᵀ (slope f (s,op P y)) :=
  PiLp.ext fun i => (first P (hf.contDiff_slice hs) y i).trans (transpose_apply P (slope f (s,op P y)) i).symm

theorem second (P : Mat 2) (hf : Graph.SpatialRegular J f) (hs : s ∈ J) (y : Plane) :
    hessian (height P f) (s,y) = Pᵀ * hessian f (s,op P y) * P := by
  ext i j
  let F (k : Fin 2) (z : Plane) := height P (spatial k f) (s,z)
  have hd (k) : DifferentiableAt ℝ (F k) y :=
    ((hf.contDiff_partial hs k).differentiable one_ne_zero _).comp y (op P).differentiableAt
  have H (k) (_ : k ∈ Finset.univ) : DifferentiableAt ℝ (fun z => P k j * F k z) y :=
    (hd k).const_mul _
  have he : (fun z => spatial j (height P f) (s,z)) = fun z => ∑ k, P k j * F k z :=
    funext fun z => first P (hf.contDiff_slice hs) z j
  have hD (k) : fderiv ℝ (F k) y (axis i) =
      ∑ l, P l i * hessian f (s,op P y) l k :=
    (hd k).lineDeriv_eq_fderiv.symm.trans (first P (hf.contDiff_partial hs k) y i)
  change lineDeriv ℝ (fun z => spatial j (height P f) (s,z)) y (axis i) = _
  rw [he,(DifferentiableAt.fun_sum H).lineDeriv_eq_fderiv,fderiv_fun_sum H,
    _root_.sum_apply,product_entry]
  simp only [fderiv_const_mul (hd _),_root_.smul_apply,smul_eq_mul,hD,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Curvature.Initial.Continuity.Transport
