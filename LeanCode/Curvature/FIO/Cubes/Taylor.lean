import Curvature.FIO.Branch.Smooth
import Curvature.FIO.CubeAverage.Basic

/-!
# Affine approximation on a distant frequency cube

Lemma 26.5 (`fio:cubes`). Apply the segment estimate first to the
frequency differential and then to the remainder. The bound is
uniform over the original spatial variable.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.FIO.Cubes

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

theorem taylor {B : Set X} (hB : Convex ℝ B) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    {z : X} (hz : z ∈ B) (hr : ∀ u ∈ B, ‖u-z‖ ≤ R)
    {f : X → ℝ} (hf : ∀ u ∈ B, DifferentiableAt ℝ f u)
    (hd : ∀ u ∈ B, DifferentiableAt ℝ (fderiv ℝ f) u)
    (h₂ : ∀ u ∈ B, ‖fderiv ℝ (fderiv ℝ f) u‖ ≤ c)
    {ξ : X} (hξ : ξ ∈ B) :
    |f ξ - (f z - fderiv ℝ f z z + fderiv ℝ f z ξ)| ≤ c * R^2 := by
  let g := f - ⇑(fderiv ℝ f z)
  have hg (u) (hu : u ∈ B) : HasFDerivAt g (fderiv ℝ f u - fderiv ℝ f z) u :=
    (hf u hu).hasFDerivAt.sub (fderiv ℝ f z).hasFDerivAt
  have he (u) (hu : u ∈ B) : ‖fderiv ℝ g u‖ ≤ c * R := by
    rw [(hg u hu).fderiv]
    exact (hB.norm_image_sub_le_of_norm_fderiv_le hd h₂ hz hu).trans
      (mul_le_mul_of_nonneg_left (hr _ hu) hc)
  have hh := hB.norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (hg u hu).differentiableAt) he hz hξ
  rw [Real.norm_eq_abs] at hh
  refine le_trans (le_of_eq ?_) (hh.trans ((mul_le_mul_of_nonneg_left
    (hr ξ hξ) (mul_nonneg hc hR)).trans_eq (by ring)))
  simp only [g,Pi.sub_apply]
  congr 1
  ring

end Curvature.FIO.Cubes

namespace Curvature.FIO.Branch.Data

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (d : Data) (σ : Sign) (N : Scale)

def affine (z x ξ : X) :=
  d.Φ σ N x z - ⟪d.Y σ N z x,z⟫ + ⟪d.Y σ N z x,ξ⟫

theorem affine_outside {z x : X} (hz : z ≠ 0) (hx : x ∉ d.K) (ξ : X) :
    d.affine σ N z x ξ = ⟪x,ξ⟫ := by
  rw [affine,d.Y_exterior σ N hz hx,d.Φ_exterior σ N hx,sub_self,zero_add]

theorem affine_bound {L c : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (x z : X)
    (hn : ∀ u ∈ closedBall z (√3 * L), u ≠ 0)
    (hd : ∀ u ∈ closedBall z (√3 * L), ‖fderiv ℝ (fderiv ℝ (d.Φ σ N x)) u‖ ≤ c)
    {ξ : X} (hξ : ξ ∈ CubeAverage.cube L z) :
    |d.Φ σ N x ξ - d.affine σ N z x ξ| ≤ c * (√3 * L)^2 := by
  rw [affine,Y_pair,Y_pair]
  have hR : 0 ≤ √3 * L := by positivity
  have hf (u) (hu : u ∈ closedBall z (√3 * L)) : ContDiffAt ℝ ∞ (d.Φ σ N x) u :=
    (d.smooth_ξ σ N x).contDiffAt (isOpen_compl_singleton.mem_nhds (hn u hu))
  refine Cubes.taylor (convex_closedBall z _) hc hR (mem_closedBall_self hR)
    (fun u hu => by rwa [← dist_eq_norm]) (fun u hu => (hf u hu).differentiableAt (by simp))
    ?_ hd (CubeAverage.cube_subset hL z hξ)
  exact fun u hu => ((hf u hu).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

end Curvature.FIO.Branch.Data
