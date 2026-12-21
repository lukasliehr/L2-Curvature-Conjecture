import Curvature.Parabolic.Fourier.Operators

/-!
# Recovering spatial orders from powers of the shifted Laplacian

The real even reciprocal symbol is an isometry of the exact
inhomogeneous Sobolev norms. Its action on classes does not
require selecting a joint pointwise Fourier representative.
-/

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology InnerProductSpace Real ComplexConjugate
noncomputable section

namespace Curvature.Parabolic.SmoothGraph.Spatial
open Sobolev (Domain Hs axis weight Complexified)
local notation "X" => Domain 2

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def order (m : ℕ) : ℝ := 4 + 2 * (m:ℝ)

def reciprocal (m : ℕ) (ξ : X) : ℂ := ((lambda ξ : ℂ) ^ m)⁻¹

theorem modulus (m : ℕ) (ξ : X) :
    ‖reciprocal m ξ‖ = weight ξ ^ (4-order m) := by
  rw [reciprocal,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg (lambda_pos ξ).le,
    lambda_eq,show 4-order m = -((2:ℝ) * (m:ℝ)) by unfold order; ring,
    Real.rpow_neg (Sobolev.weight_pos ξ).le,Real.rpow_mul_natCast (Sobolev.weight_pos ξ).le,
    Real.rpow_two]

theorem reciprocal_multiplier (m : ℕ) : Multiplier 4 (order m) (reciprocal m) :=
  ⟨by unfold reciprocal lambda; fun_prop,fun ξ => (modulus m ξ).le⟩

theorem reciprocal_real (m : ℕ) (ξ : X) : reciprocal m (-ξ) = conj (reciprocal m ξ) := by
  rw [reciprocal,reciprocal,map_inv₀,map_pow,Complex.conj_ofReal,lambda,lambda,norm_neg]

def restore (m : ℕ) : H 4 →L[ℝ] H (order m) :=
  (reciprocal_multiplier m).realOp (reciprocal_real m) ℝ

theorem restore_norm (m : ℕ) (f : H 4) : ‖restore m f‖ = ‖f‖ :=
  (reciprocal_multiplier m).norm_apply_eq (modulus m) f.val

theorem restore_eq (m : ℕ) {f w : H 4}
    (h : w.val.frequency =ᵐ[volume] fun ξ => (lambda ξ : ℂ)^m • f.val.frequency ξ) :
    realLower (show 4 ≤ order m by unfold order; exact le_add_of_nonneg_right (by positivity)) 2 ℝ (restore m w) = f := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine (realLower_frequency _ _).trans (((reciprocal_multiplier m).frequency w.val).trans ?_)
  filter_upwards [h] with ξ hξ
  have hn : (lambda ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lambda_pos ξ).ne'
  rw [reciprocal,hξ,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hn),one_smul]

end Curvature.Parabolic.SmoothGraph.Spatial
