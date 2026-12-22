import Curvature.Initial.ShellAngular.Basic

/-!
# Ordered derivatives of a composition

Keep both differentiated factors in a product, even when the
two parameter directions coincide. The first direction in the
second derivative is the outer derivative.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellAngular
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope strip horizontal vertical)
open Parabolic.Continuation (remainder)
open Parabolic.Interior (Event)
open OverlapCylinder (ℓ)
open Extension.Classical (Matrix3)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open ForcedStrip (Phase)
open SelectedAngular (Seed pointSize hessian mixed secondSize mixedSize)
open CutoffData (R)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


section
variable {X E G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : X} {A : E → G} {Z : X → E}

def dd (Z : X → E) (x : X) := fderiv ℝ (fderiv ℝ Z) x

theorem chain (hA : ContDiffAt ℝ ∞ A (Z x)) (hZ : ContDiffAt ℝ ∞ Z x) (v e : X) :
    dd (A ∘ Z) x v e = dd A (Z x) (fderiv ℝ Z x v) (fderiv ℝ Z x e) +
      fderiv ℝ A (Z x) (dd Z x v e) := by
  have ha := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  simpa only [dd,map_zero,sub_zero] using AngularChain.corrected (hA.of_le ha) (hZ.of_le ha) v e 0

theorem derivative (hZ : ContDiffAt ℝ ∞ Z x) (v e : X) :
    fderiv ℝ (fun y => fderiv ℝ Z y e) x v = dd Z x v e := by
  have hh := ((hZ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp x hh).fderiv) v

theorem linear_second (L : X →L[ℝ] E) : dd L x = 0 := by
  rw [dd,show fderiv ℝ L = fun _ => L from funext (fun z => L.fderiv),fderiv_const_apply]

theorem linear_post (hZ : ContDiffAt ℝ ∞ Z x) (L : E →L[ℝ] G) (v e : X) :
    dd (L ∘ Z) x v e = L (dd Z x v e) := by
  rw [chain L.contDiff.contDiffAt hZ,linear_second,L.fderiv]
  simp

theorem linear_pre (hA : ContDiffAt ℝ ∞ A (Z x))
    (hZ : ContDiffAt ℝ ∞ Z x) (hz : dd Z x = 0) (v e : X) :
    dd (A ∘ Z) x v e = dd A (Z x) (fderiv ℝ Z x v) (fderiv ℝ Z x e) := by
  rw [chain hA hZ,hz]
  simp

theorem prod_second {A : X → E} {B : X → G} (hA : ContDiffAt ℝ ∞ A x)
    (hB : ContDiffAt ℝ ∞ B x) (v e : X) :
    dd (fun y => (A y,B y)) x v e = (dd A x v e,dd B x v e) := by
  have hm := hA.prodMk hB
  exact Prod.ext (linear_post hm (ContinuousLinearMap.fst ℝ E G) v e).symm
    (linear_post hm (ContinuousLinearMap.snd ℝ E G) v e).symm

theorem sum_second {A B : X → E} (hA : ContDiffAt ℝ ∞ A x)
    (hB : ContDiffAt ℝ ∞ B x) (v e : X) :
    dd (fun y => A y + B y) x v e = dd A x v e + dd B x v e := by
  let L : (E × E) →L[ℝ] E := ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E
  have hh := linear_post (hA.prodMk hB) L v e
  rw [prod_second hA hB] at hh
  exact hh

theorem bilinear_second {T : X → E →L[ℝ] G} {A : X → E}
    (hT : ContDiffAt ℝ ∞ T x) (hA : ContDiffAt ℝ ∞ A x) (v e : X) :
    dd (fun y => T y (A y)) x v e = dd T x v e (A x) + fderiv ℝ T x e (fderiv ℝ A x v) +
      fderiv ℝ T x v (fderiv ℝ A x e) + T x (dd A x v e) := by
  have hl := ENat.natCast_le_of_coe_top_le_withTop le_rfl 1
  have ht := (hT.differentiableAt (by simp)).hasFDerivAt
  have ha := (hA.differentiableAt (by simp)).hasFDerivAt
  have dt := ((hT.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have da := ((hA.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (ContinuousLinearMap.apply ℝ (E →L[ℝ] G) e).hasFDerivAt.comp x dt
  have h₂ := (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp x da
  have he : (fun y => fderiv ℝ (fun t => T t (A t)) y e) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ T y e (A y)) + (fun y => T y (fderiv ℝ A y e)) := by
    filter_upwards [(hT.of_le hl).eventually (by simp),(hA.of_le hl).eventually (by simp)]
      with y hty hay
    rw [((hty.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
      (hay.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    rw [_root_.add_apply,add_comm]
    rfl
  rw [← derivative (hT.clm_apply hA),he.fderiv_eq]
  have hh := DFunLike.congr_fun (((h₁.clm_apply ha).add (ht.clm_apply h₂)).fderiv) v
  refine hh.trans ?_
  simp only [Function.comp_apply,dd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    _root_.add_apply,ContinuousLinearMap.flip_apply]
  abel

end
end Curvature.Initial.ShellAngular
