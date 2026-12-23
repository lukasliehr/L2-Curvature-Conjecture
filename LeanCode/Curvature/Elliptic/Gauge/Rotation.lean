import Curvature.Coulomb.Setting.Values
import Curvature.Elliptic.Gauge.Algebra
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix functions for rotations

The labels `st:elliptic:gauge-notation`, `st:elliptic:exponential` and
`st:elliptic:matrix-bounds` for real `3 × 3` matrices with the Frobenius norm. The exponential
of a skew matrix is the square of an orthogonal matrix, so it is a rotation. Conjugation by it
preserves the closed space of skew matrices, hence so do `J`, `K` and `M`.
-/

open MeasureTheory Set NormedSpace
open Curvature.Coulomb (Mat₃ Skew₃ Rotation₃ mem_rotation₃)
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Elliptic.Gauge

/-- The Frobenius norm of the unit matrix. -/
theorem norm_unit : ‖(1 : Mat₃)‖ = √3 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  congr 1
  simp [Matrix.one_apply]

/-- The integrand of `K` on the ball of radius `R`, uniformly in `s`. -/
theorem integrand_bound {z : Mat₃} {R s : ℝ} (hz : ‖z‖ ≤ R) (hs : s ∈ Icc (0:ℝ) 1) (Y : Mat₃) :
    ‖J (s • z) Y‖ ≤ ((√3 + Real.exp R) ^ 2 + 1) * ‖Y‖ := by
  simpa only [norm_unit] using J_bound hz hs Y

/-- The operator norm of `K` on the ball of radius `R`. -/
theorem operator_bound {z : Mat₃} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖K z‖ ≤ (√3 + Real.exp R) ^ 2 + 1 := by
  simpa only [norm_unit] using K_bound hz

theorem matrix_exp_neg_mul (z : Mat₃) : exp (-z) * exp z = 1 := exp_neg_mul z

/-- The operator `M` as the integral of conjugations in the matrix algebra. -/
theorem matrix_M_apply (z Y : Mat₃) :
    M z Y = ∫ s in (0:ℝ)..1, exp (-(s • z)) * Y * exp (s • z) := M_apply z Y

/-- The inverse of the exponential. -/
theorem exp_inverse (z : Mat₃) : exp (-z) = (exp z)⁻¹ :=
  (Matrix.inv_eq_left_inv (matrix_exp_neg_mul z)).symm

theorem transpose_exponential {z : Mat₃} (hz : z ∈ Skew₃) : (exp z).transpose = exp (-z) := by
  rw [← Matrix.exp_transpose,show z.transpose = -z from hz]

/-- The exponential of a skew matrix is a rotation. -/
theorem exp_rotation {z : Mat₃} (hz : z ∈ Skew₃) : exp z ∈ Rotation₃ := by
  refine mem_rotation₃.mpr ⟨by rw [transpose_exponential hz,matrix_exp_neg_mul],?_⟩
  have hw : ((1/2:ℝ) • z) ∈ Skew₃ := Skew₃.smul_mem _ hz
  have he : exp z = exp ((1/2:ℝ) • z) * exp ((1/2:ℝ) • z) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul]
    norm_num
  have h := congrArg Matrix.det (matrix_exp_neg_mul ((1/2:ℝ) • z))
  rw [← transpose_exponential hw,Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  rw [he,Matrix.det_mul,h]

/-- Conjugation by the exponential of a skew matrix preserves the skew matrices. -/
theorem conjugation_skew {z Y : Mat₃} (hz : z ∈ Skew₃) (hY : Y ∈ Skew₃) (s : ℝ) :
    exp (-(s • z)) * Y * exp (s • z) ∈ Skew₃ := by
  have hs : s • z ∈ Skew₃ := Skew₃.smul_mem s hz
  have hn : -(s • z) ∈ Skew₃ := Skew₃.neg_mem hs
  change (exp (-(s • z)) * Y * exp (s • z)).transpose = -(exp (-(s • z)) * Y * exp (s • z))
  rw [Matrix.transpose_mul,Matrix.transpose_mul,transpose_exponential hs,
    transpose_exponential hn,neg_neg,show Y.transpose = -Y from hY,Matrix.neg_mul,Matrix.mul_neg,
    ← Matrix.mul_assoc]

theorem C_skew {z Y : Mat₃} (hz : z ∈ Skew₃) (hY : Y ∈ Skew₃) : C z Y ∈ Skew₃ := by
  have h := conjugation_skew hz hY 1
  rw [one_smul] at h
  exact h

theorem J_skew {z Y : Mat₃} (hz : z ∈ Skew₃) (hY : Y ∈ Skew₃) : J z Y ∈ Skew₃ :=
  Skew₃.sub_mem (C_skew hz hY) hY

theorem M_skew {z Y : Mat₃} (hz : z ∈ Skew₃) (hY : Y ∈ Skew₃) : M z Y ∈ Skew₃ := by
  have hc : Continuous fun s : ℝ => exp (-(s • z)) * Y * exp (s • z) :=
    ((exp_smooth.continuous.comp (continuous_id.smul continuous_const).neg).mul
      continuous_const).mul (exp_smooth.continuous.comp (continuous_id.smul continuous_const))
  rw [matrix_M_apply]
  let q : ℝ → Skew₃ := fun s => ⟨_,conjugation_skew hz hY s⟩
  have hq : Continuous q := hc.subtype_mk _
  have h := Skew₃.subtypeL.intervalIntegral_comp_comm (hq.intervalIntegrable (μ := volume) 0 1)
  exact h ▸ (∫ s in (0:ℝ)..1, q s).2

theorem K_skew {z Y : Mat₃} (hz : z ∈ Skew₃) (hY : Y ∈ Skew₃) : K z Y ∈ Skew₃ := by
  have h : K z Y = M z Y - Y := (add_sub_cancel_left Y (K z Y)).symm
  exact h ▸ Skew₃.sub_mem (M_skew hz hY) hY

/-- The exponential of a `C¹` matrix field and its logarithmic derivative. -/
theorem exponential_field {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin n) → Mat₃} (hφ : ContDiffOn ℝ 1 φ U) :
    ContDiffOn ℝ 1 (fun x => exp (φ x)) U ∧ ∀ x ∈ U, ∀ j : Fin n,
      exp (-φ x) * fderiv ℝ (fun y => exp (φ y)) x (EuclideanSpace.basisFun (Fin n) ℝ j) =
        ∫ s in (0:ℝ)..1, exp (-(s • φ x)) *
          fderiv ℝ φ x (EuclideanSpace.basisFun (Fin n) ℝ j) * exp (s • φ x) ∧
      ∫ s in (0:ℝ)..1, exp (-(s • φ x)) *
          fderiv ℝ φ x (EuclideanSpace.basisFun (Fin n) ℝ j) * exp (s • φ x) =
        M (φ x) (fderiv ℝ φ x (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
  refine ⟨(exp_smooth.of_le (by simp)).comp_contDiffOn hφ,fun x hx j => ?_⟩
  have hd : DifferentiableAt ℝ φ x :=
    (hφ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  exact ⟨(maurer_cartan hd _).trans (matrix_M_apply _ _),(matrix_M_apply _ _).symm⟩

/-- The matrix functions are smooth, with their values at zero. -/
theorem matrix_functions : ContDiff ℝ ∞ (J : Mat₃ → Mat₃ →L[ℝ] Mat₃) ∧
    ContDiff ℝ ∞ (K : Mat₃ → Mat₃ →L[ℝ] Mat₃) ∧ ContDiff ℝ ∞ (M : Mat₃ → Mat₃ →L[ℝ] Mat₃) ∧
    ContDiff ℝ ∞ (exp : Mat₃ → Mat₃) ∧ exp (0 : Mat₃) = 1 ∧ J (0 : Mat₃) = 0 ∧
    K (0 : Mat₃) = 0 ∧ M (0 : Mat₃) = ContinuousLinearMap.id ℝ Mat₃ :=
  ⟨J_smooth,K_smooth,M_smooth,exp_smooth,exp_zero,J_zero,K_zero,M_zero⟩

end Curvature.Elliptic.Gauge
