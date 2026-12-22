import Curvature.Exterior.Interior.Cutoff.RealTest
import Curvature.Extension.Ball.Density.Pointwise
import Curvature.WaveAtlas.CutoffEstimates.Extension

/-!
# Squared cutoff and the two Hessian product errors

For `st:fd094-1:schauder-step` the test is the actual zero extension
of χ²u. Removing χ²D²u leaves two mixed terms and one term with both
derivatives on the cutoff. The mixed terms retain one factor of χ.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Interior.Cutoff

open Extension.Ball.Density (D₁ D₂ block H_smul block_product block_smul block_flip
  D₁_smul_bound D₂_smul_bound)
open Sobolev (axis)
open RadialCutoff (c₀)

def test (r s : ℝ) (u : Space → ℝ) : Space → ℝ := (χ r s • χ r s) • u

def principal (r s : ℝ) (u : Space → ℝ) (x : Space) : Array₂ := χ r s x ^ 2 • D₂ u x

def remainder (r s : ℝ) (u : Space → ℝ) := D₂ (test r s u) - principal r s u

def firstCost (r s : ℝ) := 4 * c₀ * (s-r)⁻¹
def secondCost (r s : ℝ) := 2 * (c₀^2 + c₀) * ((s-r)⁻¹)^2

variable {r s : ℝ} {u v : Space → ℝ} {x : Space}

theorem costs (hrs : r < s) : 0 ≤ firstCost r s ∧ 0 ≤ secondCost r s := by
  have := RadialCutoff.c₀_ge
  have := sub_pos.mpr hrs
  unfold firstCost secondCost
  constructor <;> positivity

theorem test_properties (hr : 0 < r) (hrs : r < s) (hu : ContDiffOn ℝ ∞ u (O s)) :
    ContDiff ℝ ∞ (test r s u) ∧ HasCompactSupport (test r s u) ∧ tsupport (test r s u) ⊆ O s := by
  obtain ⟨h,hk,ht,_⟩ := radial_cutoff (Or.inr rfl) (0:Space) hr hrs
  have hs : tsupport (χ r s • χ r s) ⊆ O s := (tsupport_smul_subset_left _ _).trans ht
  exact ⟨WaveAtlas.CutoffEstimates.smooth (V := ⟨O s,isOpen_ball⟩) (h.smul h) hs hu,
    hk.smul_right.smul_right,(tsupport_smul_subset_left _ _).trans hs⟩

private theorem product (hv : ContDiffAt ℝ ∞ v x) (hu : ContDiffAt ℝ ∞ u x) :
    ‖D₂ (v • u) x - v x • D₂ u x‖ ≤ 2 * ‖D₁ v x‖ * ‖D₁ u x‖ + ‖D₂ v x‖ * ‖u x‖ := by
  let B := fun i j => D₁ v x i • D₁ u x j
  let C := fun i j => D₂ v x i j • u x
  have he : D₂ (v • u) x = (v x • D₂ u x + block B) + (block (fun i j => B j i) + block C) := by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    exact H_smul hv hu (axis i) (axis j)
  have hB : ‖block B‖ = ‖D₁ v x‖ * ‖D₁ u x‖ :=
    block_product (D₁ v x).ofLp (D₁ u x).ofLp
  have hC : ‖block C‖ = ‖D₂ v x‖ * ‖u x‖ :=
    block_smul (fun i j => D₂ v x i j) (u x)
  rw [he,add_assoc,add_sub_cancel_left]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans_eq ?_)
  rw [block_flip B,hB,hC]
  ring

theorem remainder_point (hr : 0 < r) (hrs : r < s) (hu : ContDiffOn ℝ ∞ u (O s)) (hx : x ∈ O s) :
    ‖remainder r s u x‖ ≤ firstCost r s * ‖χ r s x • D₁ u x‖ + secondCost r s * ‖u x‖ := by
  obtain ⟨h,_,_,hχ,_,hj⟩ := radial_cutoff (Or.inr rfl) (0:Space) hr hrs
  have hv : ContDiffAt ℝ ∞ (χ r s) x := h.contDiffAt
  have h₀ : ‖χ r s x‖ ≤ 1 := (Real.norm_of_nonneg (hχ x).1).trans_le (hχ x).2
  have h₁ : ‖D₁ (χ r s) x‖ ≤ c₀ * (s-r)⁻¹ := (hj x).1
  have h₂ : ‖D₂ (χ r s) x‖ ≤ c₀ * ((s-r)⁻¹)^2 := (hj x).2
  have hc := RadialCutoff.c₀_ge
  have hd := sub_pos.mpr hrs
  have hg : ‖D₁ (χ r s • χ r s) x‖ ≤ 2 * ‖χ r s x‖ * (c₀ * (s-r)⁻¹) := by
    refine (D₁_smul_bound hv hv).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₁ (norm_nonneg (χ r s x))]
  have hh : ‖D₂ (χ r s • χ r s) x‖ ≤ secondCost r s := by
    refine (D₂_smul_bound hv hv).trans (le_trans
      (b := 1 * (c₀ * ((s-r)⁻¹)^2) + 2 * (c₀ * (s-r)⁻¹) * (c₀ * (s-r)⁻¹) +
        c₀ * ((s-r)⁻¹)^2 * 1) (by gcongr) ?_)
    unfold secondCost
    exact le_of_eq (by ring)
  have he : χ r s x ^ 2 = (χ r s • χ r s) x := sq _
  rw [remainder,Pi.sub_apply,test,principal,he,norm_smul]
  refine (product (hv.smul hv) (hu.contDiffAt (isOpen_ball.mem_nhds hx))).trans ?_
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
    (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _)).trans_eq ?_
  unfold firstCost
  ring

end Curvature.Exterior.Interior.Cutoff
