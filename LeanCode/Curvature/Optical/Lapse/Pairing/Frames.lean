import Curvature.Geometry.HarmonicBackground.Calculus
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Metricity in dual and tensor frames

For `st:xb-109:metric-pairings` the local metricity equation
propagates through dualization and tensor products. Time is an
arbitrary local curve parameter and derivatives may be one-sided.
-/

open Filter Module Set Matrix
open scoped Matrix.Norms.Frobenius Kronecker ContDiff Topology
noncomputable section

namespace Curvature.Optical.Lapse
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {J : Set ℝ} {s : ℝ} {g : ℝ → Matrix ι ι ℝ} {h : ℝ → Matrix κ κ ℝ}
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}

/-- The metric equation tested on pairs of constant frame columns. -/
def MetricFrame (g : ℝ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (J : Set ℝ) (s : ℝ) :=
  HasDerivWithinAt g (Aᵀ * g s + g s * A) J s

namespace MetricFrame

variable (H : MetricFrame g A J s)

include H in
theorem dual (hg : (g s).det ≠ 0) : MetricFrame (fun t => (g t)⁻¹) (-Aᵀ) J s := by
  obtain ⟨hd,he⟩ := HarmonicBackground.inverse_frobenius hg
  have hi := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt s H
  have hu : IsUnit (g s).det := isUnit_iff_ne_zero.mpr hg
  erw [he _] at hi
  unfold MetricFrame
  rw [Matrix.transpose_neg,Matrix.transpose_transpose]
  have hh : -(g s)⁻¹ * (Aᵀ * g s + g s * A) * (g s)⁻¹ =
      -A * (g s)⁻¹ + (g s)⁻¹ * -Aᵀ := by
    rw [neg_mul,mul_add,neg_mul,add_mul,← mul_assoc (g s)⁻¹ (g s),
      Matrix.nonsing_inv_mul _ hu,Matrix.one_mul,mul_assoc (g s)⁻¹,
      mul_assoc Aᵀ,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
    rw [neg_mul,mul_neg,add_comm,neg_add]
  rw [hh] at hi
  exact hi

private def kron :
    Matrix ι ι ℝ →L[ℝ] Matrix κ κ ℝ →L[ℝ] Matrix (ι × κ) (ι × κ) ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.kroneckerBilinear)

set_option maxHeartbeats 400000 in
include H in
theorem tensor (H' : MetricFrame h B J s) :
    MetricFrame (fun t => g t ⊗ₖ h t) (A ⊗ₖ (1 : Matrix κ κ ℝ) + (1 : Matrix ι ι ℝ) ⊗ₖ B) J s := by
  let L : Matrix ι ι ℝ →L[ℝ] Matrix κ κ ℝ →L[ℝ] Matrix (ι × κ) (ι × κ) ℝ := kron
  have hd := ContinuousLinearMap.hasDerivWithinAt_of_bilinear (B := L) H H'
  have he : (A ⊗ₖ (1 : Matrix κ κ ℝ) + (1 : Matrix ι ι ℝ) ⊗ₖ B)ᵀ * (g s ⊗ₖ h s) +
      (g s ⊗ₖ h s) * (A ⊗ₖ (1 : Matrix κ κ ℝ) + (1 : Matrix ι ι ℝ) ⊗ₖ B) =
      (Aᵀ * g s + g s * A) ⊗ₖ h s + g s ⊗ₖ (Bᵀ * h s + h s * B) := by
    rw [Matrix.transpose_add,← kroneckerMap_transpose,← kroneckerMap_transpose,
      Matrix.transpose_one,Matrix.transpose_one,add_mul,mul_add,
      ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,add_kronecker,kronecker_add]
    abel
  unfold MetricFrame
  rw [he,add_comm]
  exact hd

omit [DecidableEq ι] in
include H in
theorem entry (i j : ι) :
    HasDerivWithinAt (fun t => g t i j) ((Aᵀ * g s + g s * A) i j) J s := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ := {
    toFun M := M i j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s H

omit [DecidableEq ι] in
include H in
theorem pairing {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ}
    (hu : ∀ i, HasDerivWithinAt (fun t => u t i) (u' i) J s)
    (hv : ∀ i, HasDerivWithinAt (fun t => v t i) (v' i) J s) :
    HasDerivWithinAt (fun t => u t ⬝ᵥ (g t *ᵥ v t))
      ((u' + A *ᵥ u s) ⬝ᵥ (g s *ᵥ v s) + u s ⬝ᵥ (g s *ᵥ (v' + A *ᵥ v s))) J s := by
  let L := Aᵀ * g s + g s * A
  have he : (u' + A *ᵥ u s) ⬝ᵥ (g s *ᵥ v s) + u s ⬝ᵥ (g s *ᵥ (v' + A *ᵥ v s)) =
      u' ⬝ᵥ (g s *ᵥ v s) + u s ⬝ᵥ ((L *ᵥ v s) + g s *ᵥ v') := by
    have hc : u s ⬝ᵥ ((Aᵀ * g s) *ᵥ v s) = (A *ᵥ u s) ⬝ᵥ (g s *ᵥ v s) := by
      rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
        Matrix.transpose_transpose]
    unfold L
    rw [add_dotProduct,Matrix.mulVec_add,dotProduct_add,Matrix.add_mulVec,
      dotProduct_add,dotProduct_add,hc,Matrix.mulVec_mulVec]
    abel
  rw [he]
  simp only [dotProduct,Matrix.mulVec,Pi.add_apply,← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro i _
  exact (hu i).mul (HasDerivWithinAt.fun_sum fun j _ => (H.entry i j).mul (hv j))

end MetricFrame
end Curvature.Optical.Lapse
