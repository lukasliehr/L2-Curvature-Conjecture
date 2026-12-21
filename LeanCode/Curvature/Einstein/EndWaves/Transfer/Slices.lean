import Curvature.Einstein.State.Wave.Coordinates
import Curvature.Einstein.StateEquation

/-!
# Ambient and slice derivatives on a neighbourhood of a closed slab

For Lemmas 27.40 and 27.55 the smooth field is defined on a full
neighbourhood. Spatial derivatives on a slice and the ordinary time
derivative on the two faces are evaluated at the same ambient point.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer

open Sobolev (axis)
open Iteration (Domain)
open Reduction (State)

def slice {V : Type*} (Z : X → V) : Iteration.Field V := fun t x => Z (point t x)

variable {t : ℝ} {Ω : Set X} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : X → V}

theorem slice_smooth (_ho : IsOpen Ω) (hZ : ContDiffOn ℝ ∞ Z Ω)
    (ht : ∀ x, point t x ∈ Ω) : ContDiff ℝ ∞ (slice Z t) := by
  apply contDiffOn_univ.mp
  exact hZ.comp (spacetime.contDiff.comp
    (contDiff_const.prodMk contDiff_id)).contDiffOn (fun x _ => ht x)

theorem slice_space {x : Domain} (h : DifferentiableAt ℝ Z (point t x)) (j : Fin 3) :
    fderiv ℝ Z (point t x) (axis j.succ) =
      fderiv ℝ (slice Z t) x (axis j) := by
  have he : Iteration.inSpacetime (slice Z) = Z :=
    funext fun p => congrArg Z (point_spacePart p)
  have he' := Iteration.inSpacetime_space (F := slice Z) (p := point t x)
    (by rwa [he]) j
  rwa [he,point_time,spacePart_point] at he'

theorem slice_time {x : Domain} (h : DifferentiableAt ℝ Z (point t x)) :
    HasDerivAt (fun s => Z (point s x)) (fderiv ℝ Z (point t x) (axis 0)) t := by
  have hd : HasDerivAt (fun s => point s x) (axis 0) t := by
    rw [← spacetime_time]
    exact spacetime.hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  exact h.hasFDerivAt.comp_hasDerivAt t hd

end Curvature.Einstein.EndWaves.Transfer
