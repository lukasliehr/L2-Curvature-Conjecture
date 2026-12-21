import Curvature.Analysis.CalderonZygmund.Frozen.Root

/-!
# Multiplication on the two slots of a complex Hessian

For `st:cz-b:frozen`, the same real matrix acts on the real and
imaginary parts. Keeping their Hilbert sum avoids any extra factor.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.Frozen
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

def realPart (B : Hessian) : Mat 3 ℝ := Matrix.of fun i j => (B (i,j)).re
def imagPart (B : Hessian) : Mat 3 ℝ := Matrix.of fun i j => (B (i,j)).im

theorem norm_sq_split (B : Hessian) :
    ‖B‖^2 = ‖realPart B‖^2 + ‖imagPart B‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,frobenius_norm_sq,frobenius_norm_sq]
  simp only [realPart,imagPart,Matrix.of_apply,Complex.sq_norm,Complex.normSq_apply,
    Finset.sum_add_distrib]
  simp only [sq]

def sandwich (P : Mat 3 ℝ) (B : Hessian) : Hessian :=
  WithLp.toLp 2 fun z => ∑ a : Fin 3 × Fin 3,
    ((P z.1 a.1 * P a.2 z.2 : ℝ) : ℂ) * B a

theorem real_sandwich (P : Mat 3 ℝ) (B : Hessian) :
    realPart (sandwich P B) = P * realPart B * P := by
  ext i j
  simp only [realPart,Matrix.of_apply,sandwich,PiLp.toLp_apply,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Fintype.sum_prod_type,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem imag_sandwich (P : Mat 3 ℝ) (B : Hessian) :
    imagPart (sandwich P B) = P * imagPart B * P := by
  ext i j
  simp only [imagPart,Matrix.of_apply,sandwich,PiLp.toLp_apply,Complex.im_sum,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Fintype.sum_prod_type,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)

theorem Data.sandwich_norm (B : Hessian) :
    ‖sandwich h.root⁻¹ B‖ ≤ lam⁻¹ * ‖B‖ := by
  have hp := h.positive
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq_split,real_sandwich,imag_sandwich,mul_pow,norm_sq_split B,mul_add,
    ← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h.sandwich_bound _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (h.sandwich_bound _) _)

end Curvature.Elliptic.CZ.Frozen
