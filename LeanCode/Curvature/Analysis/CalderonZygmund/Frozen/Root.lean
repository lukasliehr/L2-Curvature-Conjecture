import Curvature.Analysis.CalderonZygmund.Localization
import Curvature.Calculus.MatrixBounds

/-!
# The positive square root of the frozen coefficient

For `st:cz-b:frozen`, select the unique positive square root once,
independently of the exponent. The same inverse is used in each
matrix slot and in the second coordinate change.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ.Frozen
open Sobolev (Domain L2Class pairing axis)
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

def quadratic (A : Mat 3 ℝ) (ξ : X) := ξ.ofLp ⬝ᵥ A *ᵥ ξ.ofLp
def symbol (A : Mat 3 ℝ) (i j : Fin 3) (ξ : X) := ξ i * ξ j / quadratic A ξ

structure Data (A : Mat 3 ℝ) (lam Λ : ℝ) : Prop where
  positive : 0 < lam
  order : lam ≤ Λ
  spectrum : A ∈ Sym 3 lam Λ

namespace Data
variable {A : Mat 3 ℝ} {lam Λ : ℝ} (h : Data A lam Λ)

include h in
theorem symmetric : A.IsSymm := (mem_Sym_iff.mp h.spectrum).1

include h in
theorem form (v : X) : lam * ‖v‖^2 ≤ quadratic A v ∧ quadratic A v ≤ Λ * ‖v‖^2 :=
  (mem_Sym_iff.mp h.spectrum).2 v

include h in
theorem quadratic_pos {ξ : X} (hξ : ξ ≠ 0) : 0 < quadratic A ξ :=
  (mul_pos h.positive (sq_pos_of_pos (norm_pos_iff.mpr hξ))).trans_le (h.form ξ).1

def root : Mat 3 ℝ := (MatrixBounds.elliptic h.symmetric h.positive h.order h.form).2.choose

theorem root_pos : h.root.PosDef :=
  (MatrixBounds.elliptic h.symmetric h.positive h.order h.form).2.choose_spec.1

theorem root_sq : h.root ^ 2 = A :=
  (MatrixBounds.elliptic h.symmetric h.positive h.order h.form).2.choose_spec.2.1

theorem root_unique {B : Mat 3 ℝ} (hb : B.PosDef) (he : B^2 = A) : B = h.root :=
  (MatrixBounds.elliptic h.symmetric h.positive h.order h.form).2.choose_spec.2.2.1 B hb he

theorem root_det : 0 < h.root.det := h.root_pos.det_pos

theorem root_symm : h.root.IsSymm := Matrix.isHermitian_iff_isSymm.mp h.root_pos.isHermitian

theorem inverse_norm : ‖euclideanOperator h.root⁻¹‖ ≤ lam^(-(1/2:ℝ)) :=
  (MatrixBounds.elliptic h.symmetric h.positive h.order h.form).2.choose_spec.2.2.2.2.2.1

theorem sandwich_bound (B : Mat 3 ℝ) : ‖h.root⁻¹ * B * h.root⁻¹‖ ≤ lam⁻¹ * ‖B‖ :=
  (MatrixBounds.elliptic h.symmetric h.positive h.order h.form).2.choose_spec.2.2.2.2.2.2 B

def coordinates : X ≃L[ℝ] X :=
  ContinuousLinearEquiv.equivOfInverse (euclideanOperator h.root) (euclideanOperator h.root⁻¹)
    (fun x => by
      rw [← euclideanOperator_mul,Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr h.root_det.ne'),euclideanOperator_one])
    (fun x => by
      rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr h.root_det.ne'),euclideanOperator_one])

theorem change_pair (v w : X) : ⟪h.coordinates v,w⟫ = ⟪v,h.coordinates w⟫ :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr h.root_pos.isHermitian _ _

theorem inverse_pair (v w : X) : ⟪h.coordinates.symm v,w⟫ = ⟪v,h.coordinates.symm w⟫ := by
  have he := h.change_pair (h.coordinates.symm v) (h.coordinates.symm w)
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply] at he
  exact he.symm

theorem square (ξ : X) : ‖h.coordinates ξ‖^2 = quadratic A ξ := by
  change ‖euclideanOperator h.root ξ‖^2 = _
  rw [← gram_matrix_form,h.root_symm.eq,← sq,h.root_sq]
  rfl

theorem entry (i : Fin 3) (ξ : X) :
    ∑ k, h.root⁻¹ i k * (h.coordinates ξ) k = ξ i :=
  congrArg (fun y : X => y i) (h.coordinates.symm_apply_apply ξ)

theorem symbol_sum (i j : Fin 3) (ξ : X) :
    ∑ k, ∑ l, (h.root⁻¹ i k * h.root⁻¹ l j) * m k l (h.coordinates ξ) = symbol A i j ξ := by
  have he (k l : Fin 3) : (h.root⁻¹ i k * h.root⁻¹ l j) * m k l (h.coordinates ξ) =
      (h.root⁻¹ i k * (h.coordinates ξ) k) * (h.root⁻¹ j l * (h.coordinates ξ) l) / quadratic A ξ := by
    rw [m,h.square,h.root_symm.inv.apply j l]
    ring
  simp_rw [he,← Finset.sum_div,← Finset.mul_sum,h.entry,← Finset.sum_mul,h.entry]
  rfl

end Data
end Curvature.Elliptic.CZ.Frozen
