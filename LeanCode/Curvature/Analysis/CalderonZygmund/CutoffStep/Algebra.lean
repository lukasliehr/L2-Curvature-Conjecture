import Curvature.Analysis.CalderonZygmund.Frozen

/-!
# Size of the curl correction

For `st:cz-b:cutoff-step`, a fixed row of the frozen matrix has
Euclidean length at most Λ. The contractions with the row and
the column of the error therefore cost at most 2Λ times the array
length. Inserting a column preserves the column norm.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.CutoffStep
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Frozen (Data trace curl Rows)

def column (k j : Fin 3) (B : Hessian) : Hessian :=
  WithLp.toLp 2 fun a => if j = a.2 then B (a.1,k) else 0

theorem col_sq (B : Hessian) (j : Fin 3) : (∑ i, ‖B (i,j)‖^2) ≤ ‖B‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Finset.sum_comm (f := fun i j => ‖B (i,j)‖^2)]
  exact Finset.single_le_sum (f := fun k => ∑ i, ‖B (i,k)‖^2)
    (fun _ _ => by positivity) (Finset.mem_univ _)

theorem row_sq (B : Hessian) (j : Fin 3) : (∑ i, ‖B (j,i)‖^2) ≤ ‖B‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun k => ∑ i, ‖B (k,i)‖^2)
    (fun _ _ => by positivity) (Finset.mem_univ _)

theorem column_le (k j : Fin 3) (B : Hessian) : ‖column k j B‖ ≤ ‖B‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  simpa [column,apply_ite norm] using col_sq B k

theorem column_mem (k j : Fin 3) {q : ℝ≥0∞} {B : X → Hessian} (hb : MemLp B q volume) :
    MemLp (fun x => column k j (B x)) q volume := by
  apply memLp_piLp_iff.mpr
  intro a
  by_cases hj : j = a.2
  · simpa only [column,PiLp.toLp_apply,if_pos hj] using hb.eval_piLp (a.1,k)
  · simp [column,hj]

variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)

include h

theorem matrix_le : ‖A‖ ≤ 2 * Λ := by
  have hp := h.positive.trans_le h.order
  refine (MatrixBounds.elliptic h.symmetric h.positive h.order h.form).1.trans
    (mul_le_mul_of_nonneg_right ?_ hp.le)
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

theorem row_length (k : Fin 3) : (∑ l, (A k l)^2) ≤ Λ^2 := by
  have hp := h.positive.trans_le h.order
  have hs : ‖euclideanOperator h.root‖ ≤ √Λ :=
    (MatrixBounds.elliptic h.symmetric h.positive h.order h.form).2.choose_spec.2.2.2.2.1
  have he : ‖euclideanOperator A (axis k)‖ ≤ Λ := by
    rw [← h.root_sq,sq,euclideanOperator_mul]
    refine ((euclideanOperator h.root).le_of_opNorm_le hs _).trans
      ((mul_le_mul_of_nonneg_left ((euclideanOperator h.root).le_of_opNorm_le hs _)
        (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Sobolev.norm_axis,mul_one,← sq,Real.sq_sqrt hp.le]
  have hl := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [euclideanOperator_apply,EuclideanSpace.real_norm_sq_eq] at hl
  change (∑ i, (A *ᵥ Pi.single k 1) i ^ 2) ≤ _ at hl
  rw [Matrix.mulVec_single_one] at hl
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (h.symmetric.apply i k))) hl

theorem row_product (k : Fin 3) (W : Hessian) (u : Fin 3 → ℂ)
    (hu : (∑ l, ‖u l‖^2) ≤ ‖W‖^2) :
    ‖∑ l, (A k l : ℂ) * u l‖ ≤ Λ * ‖W‖ := by
  have hp := h.positive.trans_le h.order
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [sq_abs]
  exact mul_le_mul (row_length h k) hu (by positivity) (sq_nonneg _)

theorem curl_le (k j : Fin 3) (W : Hessian) : ‖curl A k j W‖ ≤ 2 * Λ * ‖W‖ := by
  simp only [curl,mul_sub,Finset.sum_sub_distrib]
  rw [mul_assoc,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (row_product h k W _ (col_sq W j))
    (row_product h k W _ (row_sq W j)))

end Curvature.Elliptic.CZ.CutoffStep
