import Curvature.Graph.Heights.Translation.Geometry
import Curvature.Graph.Heights.Conjugation.Substitution

/-!
# Pointwise conjugation of the graph expression

For `st:fd030-3:heights`, differentiate the unknown in the new
labels. The inverse differential acts on both Hessian inputs
after subtraction of the second derivative of the moving map.
-/

open Filter MeasureTheory Set TopologicalSpace IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Heights.Conjugation
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 500000

abbrev First := X × ℝ × Slope
abbrev Params (E : Type*) := (ℝ × X) × E
abbrev Raw := (X × X) × ℝ × Slope
abbrev EndX := X →L[ℝ] X

scoped instance : NormedAddCommGroup (Hess →L[ℝ] Hess) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Hess) (F := Hess)
scoped instance : NormedSpace ℝ (Hess →L[ℝ] Hess) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := Hess) (F := Hess)

scoped instance : NormedAddCommGroup (Hess →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Hess) (F := ℝ)
scoped instance : NormedSpace ℝ (Hess →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := Hess) (F := ℝ)

set_option backward.isDefEq.respectTransparency false

def transform (H : EndX) : Hess →L[ℝ] Hess :=
  ((ContinuousLinearMap.compL ℝ X Slope Slope)
    ((ContinuousLinearMap.compL ℝ X X ℝ).flip H)).comp
    ((ContinuousLinearMap.compL ℝ X X Slope).flip H)

theorem transform_apply (H : EndX) (Q : Hess) (v w : X) :
    transform H Q v w = Q (H v) (H w) := rfl

theorem transform_smooth : ContDiff ℝ ∞ transform :=
  (contDiff_clm_apply_iff (𝕜 := ℝ) (E := Hess) (F := Hess) (f := transform) (n := ∞)).mpr
    fun Q => (contDiff_clm_apply_iff (𝕜 := ℝ) (E := X) (F := Slope)).mpr
      fun _ => (contDiff_clm_apply_iff (𝕜 := ℝ) (E := X) (F := ℝ)).mpr
        fun _ => (Q.contDiff.comp (contDiff_id.clm_apply contDiff_const)).clm_apply
          (contDiff_id.clm_apply contDiff_const)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {L : Layout Y p.r p.R p.N} {S : Selection p L}
    {i : Index S} (P : Ball S i)

def inverse (h x : X) : EndX := (P.linear h x).inverse

def row (h x : X) (j : Slope) : Slope := j.comp (inverse P h x)

def correction (h x : X) (j : Slope) : Hess :=
  ((ContinuousLinearMap.compL ℝ X X ℝ) (row P h x j)).comp (P.secondMap h x)

def adjusted (h x : X) (j : Slope) (Q : Hess) : Hess :=
  transform (inverse P h x) (Q - correction P h x j)

theorem adjusted_apply (h x : X) (j : Slope) (Q : Hess) (v w : X) :
    let H := inverse P h x
    adjusted P h x j Q v w =
      Q (H v) (H w) - row P h x j (P.secondMap h x (H v) (H w)) := rfl

theorem adjusted_symmetric (h x : X) (j : Slope) {Q : Hess}
    (hq : ∀ a b, Q a b = Q b a) (a b : X) :
    adjusted P h x j Q a b = adjusted P h x j Q b a := by
  simp only [adjusted_apply]
  rw [hq,P.secondMap_symmetric]

def first (r : Raw) : First :=
  (P.move r.1.2 r.1.1,r.2.1,row P r.1.2 r.1.1 r.2.2)

def expression (A : First → Hess →L[ℝ] ℝ) (B : First → ℝ)
    (s : ℝ) (h x : X) (v : ℝ) (j : Slope) (Q : Hess) : ℝ :=
  A (P.move h x,s+v,row P h x j) (adjusted P h x j Q) + B (P.move h x,s+v,row P h x j)

theorem expression_apply (A : First → Hess →L[ℝ] ℝ) (B : First → ℝ)
    (s : ℝ) (h x : X) (v : ℝ) (j : Slope) (Q : Hess) :
    let H := (P.linear h x).inverse
    let r := j.comp H
    let F := (P.move h x,s+v,r)
    expression P A B s h x v j Q =
      A F (transform H (Q - ((ContinuousLinearMap.compL ℝ X X ℝ) r).comp
        (P.secondMap h x))) + B F := rfl

theorem inverse_zero (x : X) : inverse P 0 x = ContinuousLinearMap.id ℝ X := by
  rw [inverse,P.linear_zero,ContinuousLinearMap.inverse_id]

theorem row_zero (x : X) (j : Slope) : row P 0 x j = j := by
  rw [row,inverse_zero,ContinuousLinearMap.comp_id]

theorem adjusted_zero (x : X) (j : Slope) (Q : Hess) : adjusted P 0 x j Q = Q := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [adjusted_apply,inverse_zero,ContinuousLinearMap.id_apply,
    P.second_zero,zero_apply,map_zero,sub_zero]

theorem expression_zero (A : First → Hess →L[ℝ] ℝ) (B : First → ℝ) (s : ℝ)
    (x : X) (v : ℝ) (j : Slope) (Q : Hess) :
    expression P A B s 0 x v j Q = A (x,s+v,j) Q + B (x,s+v,j) := by
  rw [expression,P.move_zero,row_zero,adjusted_zero]

def principal (A : First → Hess →L[ℝ] ℝ) (r : Raw) : Hess →L[ℝ] ℝ :=
  (A (first P r)).comp (transform (inverse P r.1.2 r.1.1))

def lower (A : First → Hess →L[ℝ] ℝ) (B : First → ℝ) (r : Raw) : ℝ :=
  B (first P r) - principal P A r (correction P r.1.2 r.1.1 r.2.2)

theorem split (A : First → Hess →L[ℝ] ℝ) (B : First → ℝ)
    (s : ℝ) (h x : X) (v : ℝ) (j : Slope) (Q : Hess) :
    let r := ((x,h),s+v,j)
    principal P A r Q + lower P A B r = expression P A B s h x v j Q := by
  dsimp only [principal,lower,expression,adjusted,first,ContinuousLinearMap.comp_apply]
  rw [map_sub (transform (inverse P h x)),map_sub (A _)]
  ring

end Curvature.Graph.Heights.Conjugation
