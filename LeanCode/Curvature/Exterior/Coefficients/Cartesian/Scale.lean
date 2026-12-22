import Curvature.Exterior.Input
import Curvature.Exterior.Trajectory.Basic
import Curvature.Extension.Classical.Final.Dyadic.Scaling

/-!
# Changing the scale of Cartesian spatial derivatives

For `st:a16-exterior:coefficients` and `st:a16-exterior:phase`, keep
the weights inside the finite sum of suprema. Pulling back by the
dilation cancels precisely the power of the radius in each summand.
The set can have a boundary, and the suprema may be infinite.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Coefficients.Cartesian

open Einstein (SpatialVector)
open Sobolev (directional coordinateDirections)
open Weighted (JetIndex degree)
open Extension.Classical (classicalPartial)
open Initial.Annulus (cNorm)
open Optical.JetProducts (jet)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : SpatialVector → E} {U V : Set SpatialVector} {m : ℕ}
    {R b : ℝ} {Y : SpatialVector}

theorem mono (h : U ⊆ V) :
    scaledNorm R U m u ≤ scaledNorm R V m u := by
  refine Finset.sum_le_sum fun _ _ => mul_le_mul_right ?_ _
  exact iSup₂_le fun y hy => le_iSup₂_of_le y (h hy) le_rfl

theorem smul (hu : ContDiff ℝ ∞ u) (a : ℝ) (R : ℝ) (U : Set SpatialVector) (m : ℕ) :
    scaledNorm R U m (fun x => a • u x) = ‖a‖ₑ * scaledNorm R U m u := by
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have he (α : Weighted.Index) (x : SpatialVector) :
      classicalPartial α (fun y => a • u y) x = a • classicalPartial α u x :=
    GraphJets.Model.post L hu.contDiffAt (coordinateDirections α)
  rw [scaledNorm, scaledNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [he,enorm_smul,ENNReal.mul_iSup]
  exact iSup_congr fun _ => iSup_congr fun _ => mul_left_comm _ _ _

theorem smul_of_nonneg (hu : ContDiff ℝ ∞ u) {a : ℝ} (ha : 0 ≤ a)
    (R : ℝ) (U : Set SpatialVector) (m : ℕ) :
    scaledNorm R U m (fun x => a • u x) = ENNReal.ofReal a * scaledNorm R U m u := by
  rw [smul hu,Real.enorm_of_nonneg ha]

theorem neg (hu : ContDiff ℝ ∞ u) (R : ℝ) (U : Set SpatialVector) (m : ℕ) :
    scaledNorm R U m (fun x => -u x) = scaledNorm R U m u := by
  simpa using smul hu (-1) R U m

theorem rescale (hu : ContDiff ℝ ∞ u) (hR : 0 < R) (U : Set SpatialVector) (m : ℕ) :
    cNorm ((fun y => R • y) ⁻¹' U) m (fun y => u (R • y)) = scaledNorm R U m u := by
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Extension.Classical.Final.partial_rescale hu hR, enorm_smul,
    Real.enorm_of_nonneg (pow_nonneg hR.le _), ENNReal.mul_iSup]
  apply le_antisymm
  · exact iSup₂_le fun y hy => le_iSup₂_of_le (R • y) hy le_rfl
  · refine iSup₂_le fun x hx => le_iSup₂_of_le (R⁻¹ • x) ?_ ?_
    · rwa [mem_preimage,smul_inv_smul₀ hR.ne']
    · rw [smul_inv_smul₀ hR.ne']

theorem jet_of_scaledNorm (hu : ContDiff ℝ ∞ u) (hR : 0 < R) (hb : 0 ≤ b)
    (h : scaledNorm R U m u ≤ ENNReal.ofReal b) (hY : R • Y ∈ U) :
    jet m (fun y => u (R • y)) Y ≤ 3^m * b := by
  have hs : ContDiff ℝ ∞ (fun y => u (R • y)) :=
    hu.comp (f := fun y => R • y) (by fun_prop)
  rw [← rescale hu hR] at h
  exact Trajectory.jet_of_cNorm hs.contDiffAt hY hb h

private theorem translated (u : SpatialVector → E) (c : SpatialVector) (v : List SpatialVector) :
    directional v (fun y => u (c+y)) = fun y => directional v u (c+y) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    funext y
    simp only [directional,ih,fderiv_comp_add_left]

theorem at_centre (hu : ContDiff ℝ ∞ u) (hR : 0 < R) (c : SpatialVector) (α : Weighted.Index) :
    classicalPartial α (fun y => u (c + lengthScale R • y)) 0 =
      lengthScale R ^ degree α • classicalPartial α u c := by
  have ht : ContDiff ℝ ∞ (fun y => u (c+y)) :=
    hu.comp (f := fun y => c+y) (by fun_prop)
  rw [Extension.Classical.Final.partial_rescale ht (scale_pos hR), smul_zero]
  simp only [classicalPartial, translated, add_zero]

end Curvature.Exterior.Coefficients.Cartesian
