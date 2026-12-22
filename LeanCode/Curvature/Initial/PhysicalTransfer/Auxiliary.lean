import Curvature.Initial.PhysicalTransfer.Physical
import Curvature.Initial.Annulus.Auxiliary.Geometric.Four
import Curvature.Initial.Annulus.Auxiliary.Geometric.Partials

/-!
# Unweighted auxiliary metric gradient in the third norm

For `st:physical-metric:word-transfer:normalized`, the auxiliary
metric is flat outside the unit ball. Apply the compactly supported
Sobolev inequality to all first partials as one Euclidean array.
Only the ordered second derivatives need the factor √2.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.PhysicalTransfer
open Extension.Classical (X Sym eSym Matrix3 matrixField Choices Setup)
open Parabolic.Graph (Field)
open Sobolev (classicalGradient Gradient gradient_norm_sq axis S₃)
open Inversion (G defect n₀ n₁ N δ)
open Annulus (CutoffInput Parameters)
open Weighted (unweightedNorm weightedNorm)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open RicciCoordinates (part hess)
open Annulus.Auxiliary.Geometric (flatten flatten_deriv part_smooth)
open Annulus.Preparation (ordered_bound)
open Continuity (orderedLength orderedNorm)
open Extension.Classical (MatArray)

variable {g : Field} (hg : ContDiff ℝ ∞ g)

theorem flatten_length (A : Matrix3) : ‖flatten A‖ = ‖A‖ := Elliptic.CZ.matrixArray_norm A

include hg

theorem second_entry (x : X) (i j : Fin 3) :
    classicalGradient (classicalGradient (flatten ∘ g)) x i j = flatten (hess g x i j) := by
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => MatArray) j
  have he : L ∘ classicalGradient (flatten ∘ g) = flatten ∘ part j g :=
    flatten_deriv hg j
  have hh := gradient_map (Cap.gradient_smooth (flatten.contDiff.comp hg)) L x i
  rw [he,gradient_map (part_smooth hg j)] at hh
  exact hh.symm

theorem second_bound (x : X) :
    ‖classicalGradient (classicalGradient (flatten ∘ g)) x‖ ≤ orderedLength g x := by
  apply le_of_sq_le_sq _ (show 0 ≤ orderedLength g x from Real.sqrt_nonneg _)
  rw [Continuity.orderedLength_sq]
  simp only [gradient_norm_sq,second_entry hg,flatten_length]
  exact le_add_of_nonneg_left (by positivity)

theorem second_norm :
    eLpNorm (classicalGradient (classicalGradient (flatten ∘ g))) 2 volume ≤
      ENNReal.ofReal (√2) * unweightedNorm ⊤ 2 (defect g) := by
  refine le_trans (b := orderedNorm g) ?_ (ordered_bound hg)
  exact eLpNorm_mono fun x => (second_bound hg x).trans (le_abs_self _)

theorem auxiliary_six (he : ∀ x : X, 1 ≤ ‖x‖ → g x = 1) :
    eLpNorm (classicalGradient g) 6 volume ≤
      ENNReal.ofReal (√2 * S₃) * unweightedNorm ⊤ 2 (defect g) := by
  have hc : HasCompactSupport (defect g) :=
    Annulus.Auxiliary.Geometric.support (fun x hx => sub_eq_zero.mpr (he x hx.le))
  have hs : HasCompactSupport (classicalGradient (flatten ∘ g)) := by
    have hh := Sobolev.classicalGradient_compact (hc.comp_left (map_zero flatten))
    have hr : flatten ∘ defect g = fun x => (flatten ∘ g) x - flatten 1 :=
      funext fun _ => map_sub ..
    rwa [hr,WaveAtlas.Spatial.gradient_const] at hh
  have hu := Sobolev.sobolev_three_smooth
    ((Cap.gradient_smooth (flatten.contDiff.comp hg)).of_le (by simp)) hs
  rw [← eLpNorm_congr_norm_ae (.of_forall (gradient_isometry hg flatten flatten_length))]
  refine hu.trans ((mul_le_mul_right (second_norm hg) _).trans_eq ?_)
  rw [mul_comm (√2),ENNReal.ofReal_mul Sobolev.S₃_pos.le,mul_assoc]

theorem auxiliary_three (he : ∀ x : X, 1 ≤ ‖x‖ → g x = 1) :
    eLpNorm (classicalGradient g) 3 volume ≤
      ENNReal.ofReal interpolation * unweightedNorm ⊤ 2 (defect g) := by
  have h₂ := unweighted_first (hg.sub (contDiff_const (c := (1:Matrix3))))
  rw [WaveAtlas.Spatial.gradient_const] at h₂
  change eLpNorm (classicalGradient g) 2 volume ≤ unweightedNorm ⊤ 2 (defect g) at h₂
  have hm := (Cap.gradient_smooth hg).continuous.aestronglyMeasurable (μ := volume)
  refine ((Weighted.three_between hm).trans (mul_le_mul' (ENNReal.rpow_le_rpow h₂ (by norm_num))
    (ENNReal.rpow_le_rpow (auxiliary_six hg he) (by norm_num)))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.ofReal_rpow_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) Sobolev.S₃_pos.le) (by norm_num),mul_left_comm,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1/2:ℝ)+1/2 = 1 by norm_num,ENNReal.rpow_one]
  rfl

end Curvature.Initial.PhysicalTransfer
