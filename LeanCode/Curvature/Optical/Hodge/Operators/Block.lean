import Curvature.Optical.Hodge.Operators.Plane

/-!
# Framed first-order operators

For `st:hodge:operators` and `st:fd110-1:blocks`, keep the matrix of
the infinitesimal rotation and the contraction of the differentiated
bundle separate. The same compact domain and graph conventions will
apply to the blocks with an extra covector slot.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sobolev (Gradient)

structure Block (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] where
  S : W →L[ℂ] W
  A : Gradient 2 W →L[ℂ] W

namespace Block

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] (D : Block W)
    (L : Coordinates)

def grad (u : X → W) (x : X) : Gradient 2 W :=
  WithLp.toLp 2 fun i => fderiv ℝ u x (L.e x i) + spin L x i • D.S (u x)

omit [IsScalarTower ℝ ℂ W] in
theorem grad_apply (u : X → W) (x : X) (i : Fin 2) :
    D.grad L u x i = fderiv ℝ u x (L.e x i) + spin L x i • D.S (u x) := rfl

def expr (u : X → W) (x : X) : W := D.A (D.grad L u x)

theorem grad_smooth {u : X → W} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (D.grad L u) := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  exact ((hu.fderiv_right (by simp)).clm_apply (L.smooth i)).add
    ((spin_smooth L i).smul ((D.S.restrictScalars ℝ).contDiff.comp hu))

theorem expr_smooth {u : X → W} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (D.expr L u) :=
  (D.A.restrictScalars ℝ).contDiff.comp (D.grad_smooth L hu)

omit [IsScalarTower ℝ ℂ W] in
theorem grad_compact {u : X → W} (hu : HasCompactSupport u) :
    HasCompactSupport (D.grad L u) := by
  apply HasCompactSupport.intro (K := tsupport u) hu
  intro x hx
  apply PiLp.ext
  intro i
  rw [grad_apply,fderiv_of_notMem_tsupport ℝ hx,zero_apply,image_eq_zero_of_notMem_tsupport hx,
    map_zero,smul_zero,zero_add,PiLp.zero_apply]

omit [IsScalarTower ℝ ℂ W] in
theorem expr_compact {u : X → W} (hu : HasCompactSupport u) : HasCompactSupport (D.expr L u) :=
  (D.grad_compact L hu).comp_left (map_zero D.A)

omit [IsScalarTower ℝ ℂ W] in
@[simp] theorem expr_zero : D.expr L (0 : X → W) = 0 := by
  have he : D.grad L (0 : X → W) = 0 := by
    funext x
    apply PiLp.ext
    intro i
    simp [grad_apply]
  funext x
  simp [expr,he]

omit [IsScalarTower ℝ ℂ W] in
theorem grad_add {u v : X → W} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    D.grad L (u + v) = D.grad L u + D.grad L v := by
  funext x
  apply PiLp.ext
  intro i
  rw [Pi.add_apply, PiLp.add_apply,grad_apply,grad_apply,grad_apply,
    fderiv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x),
    add_apply, Pi.add_apply, map_add, smul_add]
  abel

theorem grad_smul {u : X → W} (hu : ContDiff ℝ ∞ u) (c : ℂ) :
    D.grad L (c • u) = c • D.grad L u := by
  funext x
  apply PiLp.ext
  intro i
  rw [Pi.smul_apply,PiLp.smul_apply,grad_apply,grad_apply,
    fderiv_const_smul (hu.differentiable (by simp) x), smul_apply, Pi.smul_apply,
    map_smul, smul_comm _ c,smul_add]

omit [IsScalarTower ℝ ℂ W] in
theorem expr_add {u v : X → W} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    D.expr L (u + v) = D.expr L u + D.expr L v := by
  funext x
  simp only [expr,D.grad_add L hu hv,Pi.add_apply,map_add]

theorem expr_smul {u : X → W} (hu : ContDiff ℝ ∞ u) (c : ℂ) :
    D.expr L (c • u) = c • D.expr L u := by
  funext x
  simp only [expr,D.grad_smul L hu c,Pi.smul_apply,map_smul]

end Block
end Curvature.Optical.Massive
