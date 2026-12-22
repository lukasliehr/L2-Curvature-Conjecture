import Curvature.Exterior.Interior.Interpolation.Flux

/-!
# Local integration by parts for the weighted gradient

For `st:fd094-1:schauder-step` the compact factor is the test
field, so the scalar solution is used only on the open ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Interior.Interpolation

open Parabolic.Continuation.GN (power)
open Sobolev (axis CompactIn local_integration_by_parts)
open Extension.Ball.Density (D₁)

variable {r s p : ℝ} {u : Space → ℝ}

theorem pair_power (hp : 2 < p) (r s : ℝ) (u : Space → ℝ) (x : Space) :
    (∑ i, Z r s p u x i * fderiv ℝ u x (axis i)) = ‖v r s u x‖ ^ p := by
  calc
    _ = ∑ i, ‖v r s u x‖ ^ (p-2) * (v r s u x i)^2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Z,PiLp.smul_apply,smul_eq_mul,power,PiLp.smul_apply,smul_eq_mul]
      have he : v r s u x i = χ r s x * fderiv ℝ u x (axis i) := rfl
      rw [he]
      ring
    _ = _ := by
      rw [← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq,← Real.rpow_two,
        ← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) (by norm_num),sub_add_cancel]

theorem test_support (hr : 0 < r) (hrs : r < s) (p : ℝ) (u : Space → ℝ) (i : Fin 3) :
    CompactIn (O s) (fun x => Z r s p u x i) := by
  obtain ⟨_,hk,ht,_⟩ := radial_cutoff (Or.inr rfl) (0:Space) hr hrs
  refine ⟨tsupport (χ r s),hk,ht,fun x _ hx => ?_⟩
  change Z r s p u x i = 0
  rw [Z,image_eq_zero_of_notMem_tsupport hx,zero_smul,PiLp.zero_apply]

theorem identity (hr : 0 < r) (hrs : r < s) (hu : ContDiffOn ℝ ∞ u (O s)) (hp : 2 < p) :
    (∫ x, ‖v r s u x‖ ^ p ∂μ s) = -(∫ x, divZ r s p u x * u x ∂μ s) := by
  have hc (i : Fin 3) : ContDiffOn ℝ 1 (fun x => Z r s p u x i) (O s) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (Z_smooth hr hrs hu hp)
  have he (i : Fin 3) := local_integration_by_parts (μ := volume) (axis i) isOpen_ball
    (hc i) (hu.of_le (by simp)) (.inl (test_support hr hrs p u i))
  have hs : (fun x => ‖v r s u x‖ ^ p) =
      fun x => ∑ i, Z r s p u x i * fderiv ℝ u x (axis i) :=
    funext fun _ => (pair_power hp r s u _).symm
  have ht : (fun x => divZ r s p u x * u x) =
      fun x => ∑ i, fderiv ℝ (fun y => Z r s p u y i) x (axis i) * u x :=
    funext fun _ => Finset.sum_mul ..
  rw [hs,ht,μ,O,integral_finsetSum _ (fun i _ => (he i).1),
    integral_finsetSum _ (fun i _ => (he i).2.1),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (he i).2.2

end Curvature.Exterior.Interior.Interpolation
