import Curvature.Weighted.Elliptic.Comparison.Basis
import Curvature.Geometry.RicciCoordinates.Metric

/-!
# Volume and covariant two-tensor bounds for a chart matrix

Lemma `st:fd016-2:matrix`. The real matrix Q is arbitrary. Its
squared length contracts both slots against the inverse metric.
-/

open Filter MeasureTheory Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real RealInnerProductSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

open Harmonic (X)
local notation "e₀" => EuclideanSpace.basisFun (Fin 3) ℝ


namespace Comparison

open RicciCoordinates (Mat form form_axis form_symm basis basis_apply)

variable {m M : ℝ} {G : Mat 3}

def matrixSquare (G Q : Mat 3) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ r, Q i j * Q k r * (G⁻¹ i k * G⁻¹ j r)

theorem matrix_form (G : Mat 3) (v w : X) :
    form G v w = v.ofLp ⬝ᵥ G *ᵥ w.ofLp := by
  rw [RicciCoordinates.form_apply]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_left_comm]

private def twoTensor (Q : Mat 3) := Tensor.ofBilinear (form Q).toBilinForm

private theorem twoTensor_entry (Q : Mat 3) (i j : Fin 3) :
    Tensor.components (basis 3) 0 2 (twoTensor Q) (Fin.elim0,![i,j]) = Q i j := by
  rw [twoTensor,Tensor.components_eq_evaluate,Tensor.ofBilinear_apply,
    ContinuousLinearMap.toBilinForm_apply]
  simp [basis_apply,form_axis]

private theorem twoTensor_norm (Q : Mat 3) :
    ‖WithLp.toLp 2 (Tensor.components (basis 3) 0 2 (twoTensor Q))‖^2 = ‖Q‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Bochner.sum_rank_two,frobenius_norm_sq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· ^ 2) (twoTensor_entry Q i j)

theorem matrixSquare_eq (L : X ≃ₗ[ℝ] Dual ℝ X)
    (hs : ∀ u v, L u v = L v u) (h : ∀ u v, L u v = form G u v) (Q : Mat 3) :
    Tensor.metricPair L 0 2 (Tensor.ofBilinear (form Q).toBilinForm)
      (Tensor.ofBilinear (form Q).toBilinForm) = matrixSquare G Q := by
  have he : Matrix.of (fun i j => L (basis 3 i) (basis 3 j)) = G := by
    ext i j
    rw [Matrix.of_apply,h,basis_apply,basis_apply,form_axis]
  change Tensor.metricPair L 0 2 (twoTensor Q) (twoTensor Q) = _
  rw [Tensor.metricPair_components (basis 3) L hs]
  simp only [he,Bochner.sum_rank_two,twoTensor_entry,Finset.univ_eq_empty,Finset.prod_empty,
    one_mul,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,matrixSquare]

theorem matrix_bounds (hs : G.IsSymm) (hm : 0 < m) (hmM : m ≤ M)
    (h : ∀ v : X, m * ‖v‖^2 ≤ v.ofLp ⬝ᵥ G *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ G *ᵥ v.ofLp ≤ M * ‖v‖^2) (Q : Mat 3) :
    (m ^ (3/2:ℝ) ≤ √G.det ∧ √G.det ≤ M ^ (3/2:ℝ)) ∧
    0 ≤ matrixSquare G Q ∧ matrixSquare G Q ≤ m⁻¹^2 * ‖Q‖^2 := by
  have hM := hm.trans_le hmM
  have hd := (positive_matrix_bounds hs hm hmM h).2.1
  constructor
  · have hh (t : ℝ) (ht : 0 < t) : t ^ (3/2:ℝ) = √(t^3) := by
      norm_num [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul ht.le]
    rw [hh m hm,hh M hM]
    exact ⟨Real.sqrt_le_sqrt hd.1,Real.sqrt_le_sqrt hd.2⟩
  have hp (v : X) (hv : v ≠ 0) : 0 < (form G).toBilinForm v v := by
    rw [ContinuousLinearMap.toBilinForm_apply,matrix_form]
    exact (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (h v).1
  let L := (form G).toBilinForm.toDual (Tensor.positive_nondegenerate hp)
  have he (u v) : L u v = form G u v := rfl
  have hl (u v) : L u v = L v u := form_symm hs u v
  have hb (v : X) : m * ‖v‖^2 ≤ L v v ∧ L v v ≤ M * ‖v‖^2 := by
    rw [he,matrix_form]
    exact h v
  have hc := compare_sq (LinearEquiv.refl ℝ X) hl hm hmM hb (twoTensor Q)
  change m^0 * M⁻¹^2 * ‖WithLp.toLp 2 (Tensor.components (basis 3) 0 2 (twoTensor Q))‖^2 ≤
    Tensor.metricPair L 0 2 (twoTensor Q) (twoTensor Q) ∧
    Tensor.metricPair L 0 2 (twoTensor Q) (twoTensor Q) ≤
      M^0 * m⁻¹^2 * ‖WithLp.toLp 2 (Tensor.components (basis 3) 0 2 (twoTensor Q))‖^2 at hc
  rw [twoTensor_norm,pow_zero,pow_zero,one_mul,one_mul] at hc
  rw [← matrixSquare_eq L hl he]
  exact ⟨(show 0 ≤ M⁻¹^2 * ‖Q‖^2 by positivity).trans hc.1,hc.2⟩

end Comparison
end Curvature.Weighted.Elliptic
