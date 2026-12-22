import Curvature.Initial.ShellAngular.Implicit
import Curvature.Initial.ShellAngular.Rotation

/-!
# Separating the vertical component of the moving point

The remainder in the second derivative has the two distinct
first-derivative terms. These both contribute on the diagonal.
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


def shifted (p : Ambient) (f : Plane → ℝ) (l : Plane) := p + f l • axis 2
def moving (T : Rotation) (p : Ambient) (f : Plane → ℝ) (l : Plane) :=
  T l (shifted p f l)
def joint (T : Rotation) (p : Ambient) (f : Plane → ℝ) (l : Plane) : Pair :=
  (moving T p f l,pole T l)

def drift (T : Rotation) (p : Ambient) (f : Plane → ℝ) (l a : Plane) : Pair :=
  (fderiv ℝ T l a (shifted p f l), fderiv ℝ T l a (axis 2))

def bend (T : Rotation) (p : Ambient) (f : Plane → ℝ) (l a b : Plane) : Pair :=
  (dd T l a b (shifted p f l) +
    fderiv ℝ f l a • fderiv ℝ T l b (axis 2) +
    fderiv ℝ f l b • fderiv ℝ T l a (axis 2), dd T l a b (axis 2))


variable {T : Rotation} {l : Plane} {w : Sphere} {C : ℝ} {f : Plane → ℝ}
    (h : RotationAt T l w C) (hf : ContDiffAt ℝ ∞ f l)
include hf

theorem smooth_shift (p : Ambient) : ContDiffAt ℝ ∞ (shifted p f) l :=
  contDiffAt_const.add (hf.smul contDiffAt_const)

theorem shift_first (p : Ambient) (a : Plane) :
    fderiv ℝ (shifted p f) l a = fderiv ℝ f l a • axis 2 := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (axis (2:Fin 3))
  have hd := (hasFDerivAt_const p l).add
    (L.hasFDerivAt.comp l (hf.differentiableAt (by simp)).hasFDerivAt)
  have he : shifted p f = (fun _ => p) + L ∘ f := rfl
  rw [he,hd.fderiv,zero_add]
  rfl

theorem shift_second (p : Ambient) (a b : Plane) :
    dd (shifted p f) l a b = dd f l a b • axis 2 := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (axis (2:Fin 3))
  have hl : ContDiffAt ℝ ∞ (L ∘ f) l := L.contDiff.contDiffAt.comp l hf
  have hh := sum_second (contDiffAt_const (c := p)) hl a b
  rw [linear_post hf] at hh
  refine hh.trans ?_
  simp [dd,L]

include h

theorem smooth_joint (p : Ambient) : ContDiffAt ℝ ∞ (joint T p f) l :=
  (h.smooth.clm_apply (smooth_shift hf p)).prodMk h.pole_smooth

theorem joint_first (p : Ambient) (a : Plane) :
    fderiv ℝ (joint T p f) l a =
      drift T p f l a + fderiv ℝ f l a • (w.val,(0:Ambient)) := by
  have ht := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  have hu := ((smooth_shift hf p).differentiableAt (by simp)).hasFDerivAt
  have hv := (h.pole_smooth.differentiableAt (by simp)).hasFDerivAt
  have hh := DFunLike.congr_fun ((ht.clm_apply hu).prodMk hv).fderiv a
  refine hh.trans ?_
  apply Prod.ext
  · change T l (fderiv ℝ (shifted p f) l a) + fderiv ℝ T l a (shifted p f l) =
      fderiv ℝ T l a (shifted p f l) + fderiv ℝ f l a • w.val
    rw [shift_first hf,map_smul,← h.value,pole,add_comm]
  change fderiv ℝ (pole T) l a = fderiv ℝ T l a (axis 2) + fderiv ℝ f l a • (0:Ambient)
  rw [h.pole_first,smul_zero,add_zero]

theorem joint_second (p : Ambient) (a b : Plane) :
    dd (joint T p f) l a b = bend T p f l a b + dd f l a b • (w.val,(0:Ambient)) := by
  have hh := prod_second (h.smooth.clm_apply (smooth_shift hf p)) h.pole_smooth a b
  refine hh.trans ?_
  rw [bilinear_second h.smooth (smooth_shift hf p),shift_first hf,shift_first hf,
    shift_second hf,h.pole_second,map_smul,map_smul,map_smul,← h.value]
  simp [pole,bend]

end Curvature.Initial.ShellAngular
