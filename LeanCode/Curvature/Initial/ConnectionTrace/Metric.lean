import Curvature.Initial.ConnectionTrace.Array

/-! # The chain rule for the induced metric on a spatial slice -/

open Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real
noncomputable section

namespace Curvature.Initial.ConnectionTrace

open Parabolic.Graph
open RicciCoordinates (Mat form grad)
open Sobolev (axis Domain)
open SpatialBounds (partialLength gammaChange gammaConnection induced Bγ)

variable {g : Field} {f : Label → ℝ} {w : Label}

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

def bilinear : Mat 3 →L[ℝ] Chart.Form Ambient :=
  LinearMap.toContinuousLinearMap {
    toFun := form
    map_add' A B := by
      ext u v
      rw [_root_.add_apply,_root_.add_apply]
      simp only [RicciCoordinates.form_apply,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
    map_smul' t A := by
      ext u v
      rw [_root_.smul_apply,_root_.smul_apply]
      simp only [RicciCoordinates.form_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
      rfl }

def matrixOf : (Fin 2 → Fin 2 → ℝ) →L[ℝ] Mat 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem smooth (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ (fun y => f (w.1,y))) :
    ContDiff ℝ ∞ (induced g f w.1) := by
  have ht (i : Fin 2) : ContDiff ℝ ∞ (fun y => tangent f i (w.1,y)) := by
    have hu : ContDiff ℝ ∞ (fun y => spatial i f (w.1,y)) := by
      have he : (fun y => spatial i f (w.1,y)) =
          fun y => fderiv ℝ (fun z => f (w.1,z)) y (axis i) :=
        funext fun y => (hf.differentiable (by simp) y).lineDeriv_eq_fderiv
      rw [he]
      exact (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const
    exact pointMap.contDiff.comp (contDiff_const.prodMk hu)
  have hx : ContDiff ℝ ∞ (fun y => Φ f (w.1,y)) :=
    pointMap.contDiff.comp (contDiff_id.prodMk hf)
  exact matrixOf.contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    ((bilinear.contDiff.comp (hg.comp hx)).clm_apply (ht i)).clm_apply (ht j))

theorem point_vertical_smul (t : ℝ) : point 0 t = t • axis (2 : Fin 3) := by
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [axis,show Fin.last 2 = 2 by rfl]
  · have hn : j.castSucc ≠ (2:Fin 3) := Fin.castSucc_ne_last j
    simp [axis,hn]

theorem formula {J : Set ℝ} (hf : SpatialRegular J f) (hw : w ∈ strip J)
    (hg : ContDiff ℝ ∞ g) (hs : ContDiff ℝ ∞ (fun y => f (w.1,y))) (l i j : Fin 2) :
    grad (induced g f w.1) w.2 l i j =
      form (fderiv ℝ g (Φ f w) (X (slope f w) l)) (X (slope f w) i) (X (slope f w) j) +
      hessian f w l i * form (g (Φ f w)) (axis 2) (X (slope f w) j) +
      hessian f w l j * form (g (Φ f w)) (X (slope f w) i) (axis 2) := by
  have ht (a) : HasLineDerivAt ℝ (fun y => tangent f a (w.1,y))
      (hessian f w l a • axis (2 : Fin 3)) w.2 (axis l) := by
    rw [← point_vertical_smul,← hf.spatial_tangent hw]
    have hh := (hf.contDiff_tangent hw.1 a).differentiable one_ne_zero w.2
    unfold spatial
    rw [hh.lineDeriv_eq_fderiv]
    exact hh.hasFDerivAt.hasLineDerivAt _
  have hx := hf.graph_derivative hw.1 w.2 l
  unfold HasLineDerivAt at ht hx
  have ha := ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hx)
  have hd := ((bilinear.hasFDerivAt.comp_hasDerivAt 0 ha).clm_apply (ht i)).clm_apply (ht j)
  have he : HasLineDerivAt ℝ (fun y => induced g f w.1 y i j)
      ((bilinear (fderiv ℝ g (Φ f w) (X (slope f w) l)) (X (slope f w) i) +
        bilinear (g (Φ f w)) (hessian f w l i • axis 2)) (X (slope f w) j) +
        bilinear (g (Φ f w)) (X (slope f w) i) (hessian f w l j • axis 2))
      w.2 (axis l) := by simpa only [Function.comp_apply,zero_smul,add_zero] using! hd
  have hu := (smooth hg hs).differentiable (by simp) w.2
  have hed : DifferentiableAt ℝ (fun y => induced g f w.1 y i j) w.2 :=
    (RicciCoordinates.coord i j).differentiableAt.comp w.2 hu
  rw [RicciCoordinates.grad,← RicciCoordinates.part_coord hu,RicciCoordinates.part,
    ← hed.lineDeriv_eq_fderiv]
  refine he.lineDeriv.trans ?_
  rw [_root_.add_apply,map_smul,_root_.smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
  rfl

end Curvature.Initial.ConnectionTrace
