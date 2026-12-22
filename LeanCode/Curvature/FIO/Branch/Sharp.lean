import Curvature.FIO.Branch.Homogeneous
import Curvature.FIO.Branch.Cutoff

/-!
# Sharp derivative bounds for the regularized phase

Definition 26.2 and Lemma 26.3 (`st:fio-b:homogeneous-setting`,
`st:fio-b:regularization`). A single supremum covers both signs.
On a segment containing zero the radial bound at the two ends gives
the same difference estimate, without assuming differentiability at zero.
-/

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem punctured_difference {f : X → E} {C : ℝ}
    (h : ∀ ξ, ‖f ξ‖ ≤ C * ‖ξ‖)
    (hd : ∀ ξ, ξ ≠ 0 → DifferentiableAt ℝ f ξ)
    (hb : ∀ ξ, ξ ≠ 0 → ‖fderiv ℝ f ξ‖ ≤ C) (ξ ζ : X) :
    ‖f ξ - f ζ‖ ≤ C * ‖ξ-ζ‖ := by
  by_cases hz : (0:X) ∈ segment ℝ ζ ξ
  · have he := dist_add_dist_of_mem_segment hz
    rw [dist_zero_right,dist_zero_left,dist_eq_norm'] at he
    exact (norm_sub_le ..).trans ((add_le_add (h ξ) (h ζ)).trans_eq
      (by rw [← mul_add,add_comm,he]))
  · have hh (η) (hy : η ∈ segment ℝ ζ ξ) : η ≠ 0 := by
      rintro rfl
      exact hz hy
    exact (convex_segment ζ ξ).norm_image_sub_le_of_norm_fderiv_le
      (fun η hy => hd η (hh η hy)) (fun η hy => hb η (hh η hy))
      (left_mem_segment ..) (right_mem_segment ..)

theorem product_first {f : X → E} {u : X → ℝ} {ξ : X}
    (hf : DifferentiableAt ℝ f ξ) (hu : DifferentiableAt ℝ u ξ)
    (ht : u ξ ∈ Icc (0:ℝ) 1) :
    ‖fderiv ℝ (fun η => u η • f η) ξ‖ ≤ ‖fderiv ℝ f ξ‖ + ‖fderiv ℝ u ξ‖ * ‖f ξ‖ := by
  rw [fderiv_fun_smul hu hf]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_smul_of_nonneg ht.1 (fderiv ℝ f ξ)]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  · exact (ContinuousLinearMap.norm_smulRight_apply _ _).le

namespace Data
open Optical.NormalData (plus minus signs)

variable (d : Data) (σ : Sign) (N : Scale)

def Dx (x ξ : X) := fderiv ℝ (fun y => d.W σ y ξ) x

theorem Dx_homogeneous : Homogeneous d.K (d.Dx σ) :=
  (d.homogeneous σ).spatial d.compact

theorem profile_bounded :
    BddAbove {a : ℝ | ∃ (σ : Sign) (x ξ : X), ξ ≠ 0 ∧ a = ‖mixed (deviation (d.p σ)) x ξ‖} := by
  obtain ⟨A,_,ha⟩ := (d.Dx_homogeneous plus).bounds d.compact
  obtain ⟨B,_,hb⟩ := (d.Dx_homogeneous minus).bounds d.compact
  refine ⟨max A B,?_⟩
  rintro _ ⟨σ,x,ξ,hξ,rfl⟩
  rcases signs σ with rfl|rfl
  · exact (ha x ξ hξ).2.1.trans (le_max_left ..)
  · exact (hb x ξ hξ).2.1.trans (le_max_right ..)

theorem mixed_W (x : X) {ξ : X} (hξ : ξ ≠ 0) : ‖mixed (d.W σ) x ξ‖ ≤ d.κ₀ :=
  le_csSup d.profile_bounded ⟨σ,x,ξ,hξ,rfl⟩

theorem κ₀_nonneg : 0 ≤ d.κ₀ := by
  have hn : Sobolev.axis (0 : Fin 3) ≠ 0 := norm_ne_zero_iff.mp
    ((Sobolev.norm_axis _).trans_ne one_ne_zero)
  exact le_trans (by positivity) (d.mixed_W plus 0 hn)

theorem κ₀_le : d.κ₀ ≤ d.κ :=
  le_mul_of_one_le_left d.κ₀_nonneg (le_add_of_nonneg_right d.mρ_nonneg)

theorem κ_nonneg : 0 ≤ d.κ := d.κ₀_nonneg.trans d.κ₀_le

theorem Dx_le (x ξ : X) : ‖d.Dx σ x ξ‖ ≤ d.κ₀ * ‖ξ‖ := by
  by_cases h : ξ = 0
  · rw [h,(d.Dx_homogeneous σ).zero,norm_zero,norm_zero,mul_zero]
  rw [← (d.Dx_homogeneous σ).euler x h]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (d.mixed_W σ x h) (norm_nonneg _))

theorem DxV_eq (x ξ : X) : fderiv ℝ (fun y => d.V σ N y ξ) x = d.τ N ξ • d.Dx σ x ξ :=
  fderiv_fun_const_smul ((d.smooth_W_x σ ξ).differentiable (by simp) x) (d.τ N ξ)

theorem x_bound (x ξ : X) :
    ‖fderiv ℝ (fun y => d.V σ N y ξ) x‖ ≤ d.κ₀ * ‖ξ‖ := by
  have ht := d.τ_mem N ξ
  rw [DxV_eq,norm_smul_of_nonneg ht.1 (d.Dx σ x ξ)]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (d.Dx_le σ x ξ)

theorem mixed_V (x : X) {ξ : X} (hξ : ξ ≠ 0) :
    ‖mixed (d.V σ N) x ξ‖ ≤ d.κ := by
  have hd := (d.Dx_homogeneous σ).differentiable x hξ
  have hh := product_first hd ((d.smooth_τ N).differentiable (by simp) ξ) (d.τ_mem N ξ)
  rw [mixed,funext (d.DxV_eq σ N x)]
  refine hh.trans ((add_le_add (d.mixed_W σ x hξ)
    (mul_le_mul_of_nonneg_left (d.Dx_le σ x ξ) (norm_nonneg _))).trans ?_)
  have h := mul_le_mul_of_nonneg_right (d.τ_derivative_bound N ξ) d.κ₀_nonneg
  rw [κ]
  linarith only [h]

theorem x_diff_bound (x ξ ζ : X) :
    ‖fderiv ℝ (fun y => d.V σ N y ξ) x - fderiv ℝ (fun y => d.V σ N y ζ) x‖ ≤
      d.κ * ‖ξ-ζ‖ := by
  refine punctured_difference (f := fun η => fderiv ℝ (fun y => d.V σ N y η) x)
    (fun η => (d.x_bound σ N x η).trans (mul_le_mul_of_nonneg_right d.κ₀_le (norm_nonneg _)))
    ?_ (fun _ h => d.mixed_V σ N x h) ξ ζ
  intro η hη
  rw [funext (d.DxV_eq σ N x)]
  exact ((d.smooth_τ N).differentiable (by simp) η).smul
    ((d.Dx_homogeneous σ).differentiable x hη)

end Data
end Curvature.FIO.Branch
