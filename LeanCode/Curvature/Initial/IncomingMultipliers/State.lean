import Curvature.Initial.IncomingMultipliers.Action
import Curvature.Alignment.MatrixRoots.Basic

/-!
# Compact range of the incoming graph state

Lemma 53.22 (`st:fd067-2:incoming`). The state stores the nine
Cartesian metric entries, the two slopes and the lapse. On the
compact range the metric and its induced plane form are positive,
so both inverses and the two square roots are smooth there.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingMultipliers
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times)
open RicciCoordinates (Mat grad form)
open Sobolev (axis classicalGradient)
open ForcedStrip.Norms (Horizontal Represents size)
open Horizontal.FourierDerivative (part)
open PlanarMultipliers (Action)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


namespace State
open Einstein (Sym)
open RicciCoordinates (coord)
open Parabolic.Graph (gamma W N X q pointMap)

def pack (G : Mat 3) (p : Plane) (a : ℝ) : State
  | .inl (i,j) => G i j
  | .inr (.inl i) => p i
  | .inr (.inr _) => a

def read : State →L[ℝ] Mat 3 := LinearMap.toContinuousLinearMap {
  toFun z := Matrix.of fun i j => z (.inl (i,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl }

def tilt : State →L[ℝ] Plane := LinearMap.toContinuousLinearMap {
  toFun z := WithLp.toLp 2 fun i => z (.inr (.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl }

def lapse : State →L[ℝ] ℝ := ContinuousLinearMap.proj (.inr (.inr ()))

theorem read_pack (G : Mat 3) (p : Plane) (a : ℝ) : read (pack G p a) = G := rfl
theorem tilt_pack (G : Mat 3) (p : Plane) (a : ℝ) : tilt (pack G p a) = p := rfl
theorem lapse_pack (G : Mat 3) (p : Plane) (a : ℝ) : lapse (pack G p a) = a := rfl

def K : Set State := (fun z : Sym 3 × Plane × ℝ => pack z.1.val z.2.1 z.2.2) ''
  (Alignment.MatrixRoots.interval 3 (1/2) 2 ×ˢ Metric.closedBall 0 1 ×ˢ Icc (1/2) 2)

theorem compact : IsCompact K := by
  refine ((Alignment.MatrixRoots.compact 3 (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 ≤ 2)).prod
    ((isCompact_closedBall (0:Plane) 1).prod isCompact_Icc)).image ?_
  apply continuous_pi
  rintro (⟨i,j⟩|i|_)
  · exact (coord i j).continuous.comp (continuous_subtype_val.comp continuous_fst)
  · exact (PiLp.continuous_apply 2 _ i).comp continuous_snd.fst
  · exact continuous_snd.snd

theorem positive {z : State} (hz : z ∈ K) : (read z).PosDef ∧ 0 < lapse z := by
  obtain ⟨w,⟨hG,_,ha⟩,rfl⟩ := hz
  exact ⟨Alignment.MatrixRoots.subset_cone _ (by norm_num : (0:ℝ) < 1/2) hG,
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ha.1⟩

def gram (z : State) := gamma (read z) (tilt z)
def normal (z : State) := N (read z) (tilt z)
def weight (z : State) := W (read z) (tilt z)
def tangent (i : Fin 2) (z : State) := X (tilt z) i

theorem tangent_smooth (i : Fin 2) : ContDiff ℝ ∞ (tangent i) :=
  pointMap.contDiff.comp (contDiff_const.prodMk
    ((EuclideanSpace.proj i).contDiff.comp tilt.contDiff))

theorem q_smooth : ContDiff ℝ ∞ (fun z => q (tilt z)) :=
  pointMap.contDiff.comp (tilt.contDiff.neg.prodMk contDiff_const)

private def matrixOf (n : ℕ) : (Fin n → Fin n → ℝ) →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem gram_smooth : ContDiff ℝ ∞ gram := by
  have he (z : State) (i j : Fin 2) : gram z i j = form (read z) (tangent i z) (tangent j z) := rfl
  refine (matrixOf 2).contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_)
  change ContDiff ℝ ∞ (fun z => gram z i j)
  simp only [he,RicciCoordinates.form_apply]
  exact ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
    ((coord k l).contDiff.comp read.contDiff).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (tangent_smooth i)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp (tangent_smooth j)))

variable {z : State} (hz : z ∈ K)
include hz

theorem gram_pos : (gram z).PosDef := Parabolic.Graph.gamma_positive (positive hz).1 _

theorem inverse_smooth : ContDiffAt ℝ ∞ (fun x => (read x)⁻¹) z := by
  have hu := (read z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (positive hz).1.det_pos.ne')
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ hu.unit).comp z read.contDiff.contDiffAt

theorem gram_inverse_smooth : ContDiffAt ℝ ∞ (fun x => (gram x)⁻¹) z := by
  have hu := (gram z).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (gram_pos hz).det_pos.ne')
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse ℝ hu.unit).comp z gram_smooth.contDiffAt

theorem weight_pos : 0 < weight z := Parabolic.Graph.W_pos (positive hz).1 _

theorem weight_smooth : ContDiffAt ℝ ∞ weight z := by
  unfold weight W
  refine ContDiffAt.sqrt ?_ (Parabolic.Graph.form_positive (positive hz).1.inv
    (Parabolic.Graph.q_ne _)).ne'
  simp only [RicciCoordinates.form_apply]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((coord i j).contDiff.contDiffAt.comp z (inverse_smooth hz)).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp q_smooth).contDiffAt.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp q_smooth).contDiffAt)

theorem normal_smooth : ContDiffAt ℝ ∞ normal z := by
  refine ((weight_smooth hz).inv (weight_pos hz).ne').smul ?_
  apply (contDiffAt_piLp 2).mpr
  intro i
  change ContDiffAt ℝ ∞ (fun x => ∑ j, (read x)⁻¹ i j * q (tilt x) j) z
  exact ContDiffAt.sum fun j _ =>
    ((coord i j).contDiff.contDiffAt.comp z (inverse_smooth hz)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp q_smooth).contDiffAt

omit hz in
theorem det_smooth : ContDiff ℝ ∞ (fun z => (gram z).det) := by
  simp only [Matrix.det_fin_two]
  exact (((coord 0 0).contDiff.comp gram_smooth).mul ((coord 1 1).contDiff.comp gram_smooth)).sub
    (((coord 0 1).contDiff.comp gram_smooth).mul ((coord 1 0).contDiff.comp gram_smooth))

theorem density_smooth : ContDiffAt ℝ ∞ (fun x => √(gram x).det) z :=
  det_smooth.contDiffAt.sqrt (gram_pos hz).det_pos.ne'

end State
end Curvature.Initial.IncomingMultipliers
