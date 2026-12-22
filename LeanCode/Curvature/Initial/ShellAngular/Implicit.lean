import Curvature.Initial.ShellAngular.Chain

/-!
# First and second implicit identities at a fixed point

Use a germ of the graph relation. This applies both to moving
the height labels and to varying the rotation at fixed labels.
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
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : X} {r : X → ℝ} {Z : X → E} {A : E → ℝ}
    (hr : ContDiffAt ℝ ∞ r x) (hZ : ContDiffAt ℝ ∞ Z x)
    (hA : ContDiffAt ℝ ∞ A (Z x))
    (he : ∀ᶠ y in 𝓝 x, r y + A (Z y) = 0)

include hr hZ hA he

theorem implicit_first (v : X) :
    fderiv ℝ r x v + fderiv ℝ A (Z x) (fderiv ℝ Z x v) = 0 := by
  have hh : r + A ∘ Z =ᶠ[𝓝 x] fun _ => 0 := he
  have hd := (hr.differentiableAt (by simp)).hasFDerivAt.add
    ((hA.differentiableAt (by simp)).hasFDerivAt.comp x
      (hZ.differentiableAt (by simp)).hasFDerivAt)
  have hu := hh.fderiv_eq (𝕜 := ℝ)
  rw [hd.fderiv,fderiv_const_apply] at hu
  exact DFunLike.congr_fun hu v

theorem implicit_second (v e : X) :
    dd r x v e + (dd A (Z x) (fderiv ℝ Z x v) (fderiv ℝ Z x e) +
      fderiv ℝ A (Z x) (dd Z x v e)) = 0 := by
  have hh : (fun y => r y + (A ∘ Z) y) =ᶠ[𝓝 x] fun _ => 0 := he
  have hu : dd (fun y => r y + (A ∘ Z) y) x v e = 0 := by
    rw [dd,(hh.fderiv (𝕜 := ℝ)).fderiv_eq]
    simp
  rw [sum_second hr (hA.comp x hZ),chain hA hZ] at hu
  exact hu

end

abbrev Pair := Ambient × Ambient

def dir (w : Sphere) : ℝ →L[ℝ] Ambient := ContinuousLinearMap.toSpanSingleton ℝ w.val

def flatGraph (X : Label →L[ℝ] Ambient) (w : Sphere) (f : Label → ℝ) (z : Label) : Pair :=
  (X z + dir w (f z),w.val)

def velocity (X : Label →L[ℝ] Ambient) (w : Sphere) (f : Label → ℝ)
    (z : Label) (v : Label) :=
  X v + fderiv ℝ f z v • w.val

variable {X : Label →L[ℝ] Ambient} {w : Sphere} {f : Label → ℝ} {z : Label}
    (hf : ContDiffAt ℝ ∞ f z)
include hf

theorem smooth_flat (X : Label →L[ℝ] Ambient) (w : Sphere) :
    ContDiffAt ℝ ∞ (flatGraph X w f) z :=
  (X.contDiff.contDiffAt.add ((dir w).contDiff.contDiffAt.comp z hf)).prodMk contDiffAt_const

theorem first_flat (X : Label →L[ℝ] Ambient) (w : Sphere) (v : Label) :
    fderiv ℝ (flatGraph X w f) z v = (velocity X w f z v,0) := by
  have hd := (X.hasFDerivAt.add ((dir w).hasFDerivAt.comp z
    (hf.differentiableAt (by simp)).hasFDerivAt)).prodMk (hasFDerivAt_const w.val z)
  exact DFunLike.congr_fun hd.fderiv v

theorem second_flat (X : Label →L[ℝ] Ambient) (w : Sphere) (v e : Label) :
    dd (flatGraph X w f) z v e = (dd f z v e • w.val,0) := by
  have hL : ContDiffAt ℝ ∞ (dir w ∘ f) z := (dir w).contDiff.contDiffAt.comp z hf
  have hh := prod_second (X.contDiff.contDiffAt.add hL) (contDiffAt_const (c := w.val)) v e
  rw [sum_second X.contDiff.contDiffAt hL,linear_post hf,linear_second] at hh
  refine hh.trans ?_
  simp [dd,dir]

end Curvature.Initial.ShellAngular
