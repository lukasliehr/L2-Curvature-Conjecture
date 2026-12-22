import Curvature.Elliptic.ScalarChart.Coefficients.Norms

/-!
# The squared leaf length of a covariant two-tensor

Part 7, used in `st:fd038-2:lapse-initial`. For a tensor with the Cartesian matrix `k` the
geometric square `|k|_g²` lies between `|k|²/4` and `4|k|²`, and is a continuous function.
-/

open Filter MeasureTheory Set Matrix Manifold IsManifold
open scoped ENNReal ContDiff Matrix.Norms.Frobenius RealInnerProductSpace Manifold
noncomputable section

namespace Curvature.Elliptic.ScalarChart

open Initial.ForcedStrip (AmbientTensor)
open Initial.ForcedStrip.Norms (length length_nonneg length_sq)
open Initial.Local (ambient)

local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {g k : Field Mat} (hg : Metric g)

/-- The Cartesian array of the covariant tensor with matrix `k`. -/
def twoArray (A : Mat) : AmbientTensor 0 2 := WithLp.toLp 2 fun K => A (K.2 0) (K.2 1)

theorem twoArray_norm (A : Mat) : ‖twoArray A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, frobenius_norm_sq, Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ Fin.elim0]
  simp only [DivCurl.sum_tuples_succ, Fintype.sum_subsingleton _ Fin.elim0]
  rfl

/-- The tensor with matrix `k` in the sense of arrays and of bilinear fields. -/
theorem tensor_twoArray (k : Field Mat) (x : Point) :
    tensor (twoArray (k x)) = Tensor.ofFormField (ambient k) x := by
  let B : LinearMap.BilinForm ℝ Point := ContinuousLinearMap.toBilinForm (ambient k x)
  have h : tensor (twoArray (k x)) = Tensor.ofBilinear B := by
    refine (LinearEquiv.symm_apply_eq _).mpr (funext fun K => ?_)
    rw [Tensor.components_eq_evaluate, Tensor.ofBilinear_apply]
    have hb (j : Index) : (b₃).toBasis j = RicciCoordinates.axis j := RicciCoordinates.basis_apply j
    rw [Function.comp_apply, Function.comp_apply, hb, hb]
    exact (RicciCoordinates.form_axis (k x) (K.2 0) (K.2 1)).symm
  exact h

/-- The geometric square `|k|_g²` on the leaf. -/
def tensorSquare (k : Field Mat) (x : Point) : ℝ :=
  hg.riemannian.tensorNorm (Tensor.ofFormField (ambient k) x) ^ 2

theorem tensorSquare_eq (k : Field Mat) (x : Point) :
    tensorSquare hg k x = length (g x) (twoArray (k x)) ^ 2 := by
  rw [tensorSquare, ← tensor_twoArray, hg.tensor_length]

theorem tensorSquare_nonneg (k : Field Mat) (x : Point) : 0 ≤ tensorSquare hg k x := sq_nonneg _

theorem tensorSquare_bounds (k : Field Mat) (x : Point) :
    (1/4:ℝ) * ‖k x‖ ^ 2 ≤ tensorSquare hg k x ∧ tensorSquare hg k x ≤ 4 * ‖k x‖ ^ 2 := by
  obtain ⟨hl,hu⟩ := hg.length_bounds x (twoArray (k x))
  rw [twoArray_norm] at hl hu
  have h₁ : (2:ℝ) ^ (-(((0+2 : ℕ) : ℝ)/2)) = 1/2 := by norm_num [Real.rpow_neg]
  have h₂ : (2:ℝ) ^ (((0+2 : ℕ) : ℝ)/2) = 2 := by norm_num
  rw [h₁] at hl
  rw [h₂] at hu
  rw [tensorSquare_eq]
  have hn := norm_nonneg (k x)
  have hp := length_nonneg (g x) (twoArray (k x))
  constructor
  · nlinarith [pow_le_pow_left₀ (by positivity) hl 2]
  · nlinarith [pow_le_pow_left₀ hp hu 2]

theorem tensorSquare_continuous (hk : Continuous k) : Continuous (tensorSquare hg k) := by
  have he : tensorSquare hg k = fun x => ∑ K : Initial.ForcedStrip.Slot 0 2, k x (K.2 0) (K.2 1) *
      ∑ L : Initial.ForcedStrip.Slot 0 2, (∏ j, (g x)⁻¹ (K.2 j) (L.2 j)) *
        k x (L.2 0) (L.2 1) := by
    funext x
    rw [tensorSquare_eq, length_sq (hg.positive x)]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [mulVec, dotProduct]
    refine congrArg (k x (K.2 0) (K.2 1) * ·) (Finset.sum_congr rfl fun L _ => ?_)
    rw [Initial.ForcedStrip.Norms.matrix_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rfl
  have hi : Continuous fun x => (g x)⁻¹ := hg.inverse_smooth.continuous
  have hc (i j : Index) : Continuous fun x => k x i j :=
    (RicciCoordinates.coord i j).continuous.comp hk
  have hc' (i j : Index) : Continuous fun x => (g x)⁻¹ i j :=
    (RicciCoordinates.coord i j).continuous.comp hi
  rw [he]
  exact continuous_finsetSum _ fun K _ => (hc _ _).mul (continuous_finsetSum _ fun L _ =>
    (continuous_finsetProd _ fun j _ => hc' _ _).mul (hc _ _))

end Curvature.Elliptic.ScalarChart
