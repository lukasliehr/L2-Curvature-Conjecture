import Curvature.Initial.PacketInput.Smooth
import Curvature.Initial.AngularChain.Calculus
import Curvature.Analysis.CalderonZygmund.Localization.Arrays

/-!
# Components of the scalar packet state

Use fixed Cartesian projections with the Frobenius norm on the
metric component. These linear maps commute with the differentiated
fields, including the connection correction in the mixed Hessian.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open Elliptic.CZ (matrixArray matrixArray_norm)
open AngularChain (d)
abbrev Entries := EuclideanSpace ℝ (Fin 3 × Fin 3)

def direction : State →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => z.fst.fst
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def metric : State →L[ℝ] Entries :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => matrixArray z.fst.snd.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def lapse : State →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => z.snd.fst
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def normal : State →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => z.snd.snd
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem state_norm (z : State) :
    ‖z‖ ≤ ‖direction z‖ + ‖metric z‖ + ‖lapse z‖ + ‖normal z‖ := by
  have he : ‖z‖^2 = (‖direction z‖^2 + ‖metric z‖^2) + (‖lapse z‖^2 + ‖normal z‖^2) := by
    rw [State.norm_sq,show ‖metric z‖ = ‖z.fst.snd.val‖ from matrixArray_norm _,Real.norm_eq_abs
      (lapse z),sq_abs]
    rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [he]
  nlinarith [mul_nonneg (norm_nonneg (direction z)) (norm_nonneg (metric z)),
    mul_nonneg (show 0 ≤ ‖direction z‖ + ‖metric z‖ by positivity) (norm_nonneg (lapse z)),
    mul_nonneg (show 0 ≤ ‖direction z‖ + ‖metric z‖ + ‖lapse z‖ by positivity) (norm_nonneg (normal z))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space → E} {x : Space}

theorem proj_first (L : E →L[ℝ] F) (hf : DifferentiableAt ℝ f x) (v : Space) :
    L (fderiv ℝ f x v) = fderiv ℝ (L ∘ f) x v :=
  DFunLike.congr_fun (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv.symm v

theorem proj_second (L : E →L[ℝ] F) (hf : ContDiffAt ℝ ∞ f x) (v w c : Space) :
    L (fderiv ℝ (fderiv ℝ f) x v w - fderiv ℝ f x c) =
    fderiv ℝ (fderiv ℝ (L ∘ f)) x v w - fderiv ℝ (L ∘ f) x c := by
  have hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  rw [AngularChain.corrected L.contDiff.contDiffAt (hf.of_le hn)]
  rw [show fderiv ℝ L = fun _ => L from funext (fun _ => L.fderiv)]
  simp

theorem proj_angular (L : E →L[ℝ] F) {g : Sphere → E} {w : Sphere}
    (hg : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ g w) (v : planeAt w) :
    L (d g w v) = d (L ∘ g) w v :=
  proj_first L ((AngularChain.extension hg).differentiableAt (by simp)) v.val

theorem angular_id (w : Sphere) (v : planeAt w) :
    d (fun z : Sphere => z.val) w v = v.val := by
  obtain ⟨e,rfl⟩ := (Angular.identifyPlane w).surjective v
  exact AngularChain.first_eq (contMDiff_coe_sphere w) e

end Curvature.Initial.SmoothProfile
