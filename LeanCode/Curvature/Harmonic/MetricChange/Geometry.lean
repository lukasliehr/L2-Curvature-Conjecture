import Curvature.Harmonic.MetricChange.Calculus

/-!
# Inverting the coordinate differential

For `st:fd019-3:metric-change`, move the two inverse Jacobians to the
outside of the metric error before differentiating in the source.
The resulting equality holds on the open chart source, hence also for
the first and second derivatives there.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.MetricChange

open Extension.Ball.Density
open RicciCoordinates (Mat)

variable {U : Set X} {g : X → Mat 3} {Y : X → X} {K : ℝ} {χ : OpenPartialHomeomorph X X}
    {x : X}

theorem matrixOf_operator (A : Mat 3) : matrixOf (euclideanOperator A) = A := by
  ext i j
  change euclideanOperator A (Sobolev.axis j) i = _
  rw [euclideanOperator_apply]
  change (A *ᵥ Pi.single j 1) i = A i j
  rw [Matrix.mulVec_single_one]
  rfl

theorem matrixOf_bound {L : X →L[ℝ] X} (h : ‖L‖ ≤ K) : ‖matrixOf L‖ ≤ 3*K := by
  have hK := (norm_nonneg _).trans h
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  apply le_of_sq_le_sq _ (by positivity)
  rw [matrix_basis_sum _ e, operator_matrixOf]
  calc
    _ ≤ ∑ _ : Fin 3, K^2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (by simpa using L.le_of_opNorm_le h (e i)) _
    _ ≤ (3*K)^2 := by simp; nlinarith [sq_nonneg K]

theorem jac_right_inverse (hi : (fderiv ℝ Y x).IsInvertible) :
    jac Y x * matrixOf (fderiv ℝ Y x).inverse = 1 := by
  apply (Function.LeftInverse.injective (f := euclideanOperator) (g := matrixOf) matrixOf_operator)
  ext1 v
  rw [euclideanOperator_mul, operator_jac, operator_matrixOf, hi.self_apply_inverse,
    euclideanOperator_one]

theorem Data.det_ne (h : Data U Y g K) (hx : x ∈ U) : (jac Y x).det ≠ 0 := by
  have hu : IsUnit (jac Y x) := isUnit_of_mul_isUnit_left
    (show IsUnit (jac Y x * matrixOf (fderiv ℝ Y x).inverse) by
      rw [jac_right_inverse (h.invertible _ hx)]; exact isUnit_one)
  exact ((jac Y x).isUnit_iff_isUnit_det.mp hu).ne_zero

theorem Data.jac_inv_bound (h : Data U Y g K) (hx : x ∈ U) : ‖(jac Y x)⁻¹‖ ≤ 3*K := by
  rw [Matrix.inv_eq_right_inv (jac_right_inverse (h.invertible _ hx))]
  exact matrixOf_bound (h.inverse _ hx)

theorem Data.inverse_jac (h : Data U Y g K) (hD : χ.source ⊆ U)
    (hy : EqOn Y χ χ.source) (hz : ContDiffOn ℝ ∞ χ.symm χ.target) (hx : x ∈ χ.source) :
    jac χ.symm (Y x) = (jac Y x)⁻¹ := by
  have hx' : Y x ∈ χ.target := by rw [hy hx]; exact χ.map_source hx
  have hY := df (h.smooth.contDiffAt (h.openSet.mem_nhds (hD hx)))
  have hZ := df (hz.contDiffAt (χ.open_target.mem_nhds hx'))
  have he : χ.symm ∘ Y =ᶠ[𝓝 x] id := by
    filter_upwards [χ.open_source.mem_nhds hx] with y hh
    rw [Function.comp_apply, hy hh, χ.left_inv hh, id_eq]
  have hc := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hZ hY, fderiv_id] at hc
  symm
  apply Matrix.inv_eq_right_inv
  rw [mul_eq_one_comm]
  apply (Function.LeftInverse.injective (f := euclideanOperator) (g := matrixOf) matrixOf_operator)
  ext1 v
  rw [euclideanOperator_mul, operator_jac, operator_jac, euclideanOperator_one]
  exact DFunLike.congr_fun hc v

theorem Data.smooth_changed (h : Data U Y g K) (hD : χ.source ⊆ U)
    (hz : ContDiffOn ℝ ∞ χ.symm χ.target) :
    ContDiffOn ℝ ∞ (changed g χ.symm - 1) χ.target := by
  have hJ := smooth_jac χ.open_target hz
  have hg := h.metric.comp hz (fun _ hx => hD (χ.map_target hx))
  exact (((transpose.contDiff.comp_contDiffOn hJ).mul hg).mul hJ).sub contDiffOn_const

theorem Data.pull_error (h : Data U Y g K) (hD : χ.source ⊆ U)
    (hy : EqOn Y χ χ.source) (hz : ContDiffOn ℝ ∞ χ.symm χ.target) :
    EqOn ((changed g χ.symm - 1) ∘ Y)
      (fun x => ((jac Y x)⁻¹)ᵀ * error g Y x * (jac Y x)⁻¹) χ.source := by
  intro x hx
  have hz' : χ.symm (Y x) = x := by rw [hy hx, χ.left_inv hx]
  have hi := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.det_ne (hD hx)))
  simp only [Function.comp_apply, Pi.sub_apply, Pi.one_apply, changed,
    h.inverse_jac hD hy hz hx, hz', error, euclideanMetric_eq]
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc _ (jac Y x)ᵀ,
    ← Matrix.transpose_mul, hi, Matrix.transpose_one, Matrix.one_mul, hi]

end Curvature.Harmonic.MetricChange
