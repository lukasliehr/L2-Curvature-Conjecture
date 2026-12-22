import Curvature.Elliptic.ReferenceChart
import Curvature.Elliptic.ScalarChart.Coefficients.Pointwise

/-!
# Orthonormal frame matrices for a chart metric

Part 7, `st:fd038-2:coefficients`. The column matrix `E` of an orthonormal frame satisfies
`Eᵀ g E = 1`, hence `E Eᵀ = g⁻¹`. The two identities `|v|² = (Ev)ᵀ g (Ev)` and
`|Eᵀ v|² = vᵀ g⁻¹ v` give the bounds for `E` and for its transpose. An orthonormal basis of
the span of the entries transfers them to arrays with values in an inner product space.
-/

open Set Matrix
open scoped ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.ScalarChart

open ReferenceChart (Orthonormal column read)
open Sobolev (gradient_norm_sq)

variable {g e : Field Mat} {G E : Mat}

/-- Orthonormality of the columns as a matrix identity. -/
theorem orthonormal_iff : Orthonormal g e ↔ ∀ x, (e x)ᵀ * g x * e x = 1 := by
  have he (x : Point) (i j : Index) :
      (column e x i).ofLp ⬝ᵥ g x *ᵥ (column e x j).ofLp = ((e x)ᵀ * g x * e x) i j := by
    rw [Matrix.mul_assoc]
    rfl
  refine forall_congr' fun x => ⟨fun h => ?_, fun h i j => ?_⟩
  · ext i j
    rw [← he, h i j, Matrix.one_apply]
  · rw [he, h, Matrix.one_apply]

theorem frame_inverse (hE : Eᵀ * G * E = 1) : E * Eᵀ = G⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.mul_assoc]
  exact mul_eq_one_comm.mp (by rw [← Matrix.mul_assoc]; exact hE)

theorem frame_quadratic (hE : Eᵀ * G * E = 1) (v : Point) :
    (euclideanOperator E v).ofLp ⬝ᵥ G *ᵥ (euclideanOperator E v).ofLp = ‖v‖^2 := by
  have h : (euclideanOperator E v).ofLp ⬝ᵥ G *ᵥ (euclideanOperator E v).ofLp =
      v.ofLp ⬝ᵥ (Eᵀ * G * E) *ᵥ v.ofLp := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v.ofLp Eᵀ,
      vecMul_transpose]
    rfl
  rw [h, hE, one_mulVec, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

private theorem roots {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : (1/2:ℝ) * a^2 ≤ b^2)
    (hu : b^2 ≤ 2 * a^2) : (√2)⁻¹ * a ≤ b ∧ b ≤ √2 * a := by
  have h₂ : (√2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨le_of_sq_le_sq ?_ hb, le_of_sq_le_sq ?_ (by positivity)⟩
  · rwa [mul_pow, inv_pow, h₂, ← one_div]
  · rwa [mul_pow, h₂]

/-- The squared bounds for `E` and `Eᵀ`. -/
theorem Metric.frame_sq (hg : Metric g) {x : Point} (hE : Eᵀ * g x * E = 1) (v : Point) :
    ((1/2:ℝ) * ‖v‖^2 ≤ ‖euclideanOperator E v‖^2 ∧ ‖euclideanOperator E v‖^2 ≤ 2 * ‖v‖^2) ∧
    (1/2:ℝ) * ‖v‖^2 ≤ ‖euclideanOperator Eᵀ v‖^2 ∧ ‖euclideanOperator Eᵀ v‖^2 ≤ 2 * ‖v‖^2 := by
  have h := hg.bounds x (euclideanOperator E v)
  rw [frame_quadratic hE] at h
  have ht := gram_matrix_form Eᵀ v
  rw [transpose_transpose, frame_inverse hE] at ht
  rw [← ht]
  exact ⟨⟨by linarith [h.2], by linarith [h.1]⟩, hg.inverse_bounds x v⟩

/-- `2^{-1/2} |v| ≤ |E v| ≤ 2^{1/2} |v|`, and the same for `Eᵀ`. -/
theorem Metric.frame_bounds (hg : Metric g) {x : Point} (hE : Eᵀ * g x * E = 1) (v : Point) :
    ((√2)⁻¹ * ‖v‖ ≤ ‖euclideanOperator E v‖ ∧ ‖euclideanOperator E v‖ ≤ √2 * ‖v‖) ∧
    (√2)⁻¹ * ‖v‖ ≤ ‖euclideanOperator Eᵀ v‖ ∧ ‖euclideanOperator Eᵀ v‖ ≤ √2 * ‖v‖ := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hg.frame_sq hE v
  exact ⟨roots (norm_nonneg _) (norm_nonneg _) h₁ h₂, roots (norm_nonneg _) (norm_nonneg _) h₃ h₄⟩

/-- The bounds in the frame conventions of the reference chart. -/
theorem Metric.column_bounds (hg : Metric g) (he : Orthonormal g e) (x v : Point) :
    ((√2)⁻¹ * ‖v‖ ≤ ‖euclideanOperator (e x) v‖ ∧ ‖euclideanOperator (e x) v‖ ≤ √2 * ‖v‖) ∧
    (√2)⁻¹ * ‖v‖ ≤ ‖euclideanOperator (e x)ᵀ v‖ ∧ ‖euclideanOperator (e x)ᵀ v‖ ≤ √2 * ‖v‖ :=
  hg.frame_bounds (orthonormal_iff.mp he x) v

section Values

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Quadratic bounds of a matrix on `ℝ³` hold on arrays with values in `V`. -/
theorem array_bounds {A : Mat} {a b : ℝ} (h : ∀ v : Point,
    a * ‖v‖^2 ≤ ‖euclideanOperator A v‖^2 ∧ ‖euclideanOperator A v‖^2 ≤ b * ‖v‖^2) (T : Form V) :
    a * ‖T‖^2 ≤ ‖(WithLp.toLp 2 fun j => ∑ i, A j i • T i : Form V)‖^2 ∧
    ‖(WithLp.toLp 2 fun j => ∑ i, A j i • T i : Form V)‖^2 ≤ b * ‖T‖^2 := by
  let W := Submodule.span ℝ (range T.ofLp)
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (finite_range _)
  let o := stdOrthonormalBasis ℝ W
  let z (i : Index) : W := ⟨T i, Submodule.subset_span ⟨i, rfl⟩⟩
  let c (k : Fin (Module.finrank ℝ W)) : Point := WithLp.toLp 2 fun i => ⟪o k, z i⟫
  have hn (w : W) : ‖w‖^2 = ∑ k, ⟪o k, w⟫^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (o.sum_sq_norm_inner_right w).symm
  have hT : ‖T‖^2 = ∑ k, ‖c k‖^2 := by
    simp only [gradient_norm_sq T, EuclideanSpace.real_norm_sq_eq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hn (z i)
  have hA : ‖(WithLp.toLp 2 fun j => ∑ i, A j i • T i : Form V)‖^2 =
      ∑ k, ‖euclideanOperator A (c k)‖^2 := by
    simp only [gradient_norm_sq, EuclideanSpace.real_norm_sq_eq (euclideanOperator A _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw : (∑ i, A j i • T i) = ((∑ i, A j i • z i : W) : V) := by
      simp [z]
    change ‖∑ i, A j i • T i‖^2 = _
    rw [hw]
    refine (hn (∑ i, A j i • z i)).trans ?_
    refine Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
  rw [hT, hA, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => (h (c k)).1, Finset.sum_le_sum fun k _ => (h (c k)).2⟩

/-- Passing from coordinate derivatives to frame derivatives, `dF = Eᵀ DF`. -/
theorem Metric.read_bounds (hg : Metric g) (he : Orthonormal g e) (T : Field (Form V))
    (x : Point) :
    (√2)⁻¹ * ‖T x‖ ≤ ‖read e T x‖ ∧ ‖read e T x‖ ≤ √2 * ‖T x‖ := by
  obtain ⟨h₁, h₂⟩ := array_bounds (fun v => (hg.frame_sq (orthonormal_iff.mp he x) v).2) (T x)
  exact roots (norm_nonneg _) (norm_nonneg _) h₁ h₂

end Values

end Curvature.Elliptic.ScalarChart
