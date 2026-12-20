import Curvature.Extension.Radial.MatrixRay

/-!
# Scalar profile and its adjoint identity

Part 5, `sc:ce-radial:profiles` with gain two. The trace of the adjoint
is minus twice the Laplacian. This cancels the diagonal part of the
profile and leaves the second derivative on the positive ray.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Distributions

noncomputable section

namespace Curvature.Extension.Radial

open Sobolev

variable {h : X → ℝ}

theorem expand_left_two (h : X → ℝ) (x z u : X) :
    directional [z,u] h x = ∑ i, z i * directional [basisVector i,u] h x := by
  let L := fderiv ℝ (directional [u] h) x
  have H := congrArg L (sum_coord_axis z)
  rw [map_sum] at H
  simpa only [map_smul, smul_eq_mul] using! H.symm

theorem second_expansion (hh : ContDiff ℝ ∞ h) (x z : X) :
    directional [z,z] h x = ∑ i, ∑ j, z i * z j * partial₂ i j h x := by
  have hs (i j : X) : directional [i,j] h x = directional [j,i] h x :=
    directional_perm (j := 2) isOpen_univ ((contDiff_infty.mp hh 2).contDiffOn)
      le_rfl (List.Perm.swap _ _ _) (mem_univ x)
  rw [expand_left_two]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs, expand_left_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs, mul_assoc]
  rfl

theorem LStar_smooth (hh : ContDiff ℝ ∞ h) (i j : Spatial) :
    ContDiff ℝ ∞ (fun x => LStar h x i j) := by
  simp only [LStar, Matrix.of_apply, laplace]
  split
  · exact (partial₂_smooth hh i j).sub (ContDiff.sum fun k _ => partial₂_smooth hh k k)
  exact (partial₂_smooth hh i j).sub contDiff_const

theorem LStar_compact (hk : HasCompactSupport h) (i j : Spatial) :
    HasCompactSupport (fun x => LStar h x i j) := by
  have he (k l : Spatial) : HasCompactSupport (partial₂ k l h) :=
    directional_compact hk [basisVector k, basisVector l]
  simp only [LStar, Matrix.of_apply, laplace]
  split
  · apply (he i j).sub
    apply HasCompactSupport.of_support_subset_isCompact hk
    refine Function.support_subset_iff'.mpr ?_
    intro x hx
    apply Finset.sum_eq_zero
    intro k _
    exact image_eq_zero_of_notMem_tsupport (f := directional [basisVector k, basisVector k] h)
      (fun hh => hx (directional_support _ hh))
  simpa using he i j

theorem LStar_trace (h : X → ℝ) (x : X) : (LStar h x).trace = -2 * laplace h x := by
  simp only [Matrix.trace, Matrix.diag_apply, LStar, Matrix.of_apply, if_true,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Spatial, Fintype.card_fin,
    nsmul_eq_mul, laplace]
  push_cast
  ring

def scalarProfile (d : Dir) (z : X) : Matrix3 :=
  Matrix.of fun i j => density d z * (z i * z j - if i = j then ‖z‖ ^ 2 / 2 else 0)

theorem scalarProfile_compact (d : Dir) : CompactProfile d (scalarProfile d) where
  smooth i j := by
    have H := density_smooth d
    simp only [scalarProfile, Matrix.of_apply]
    split
    · exact H.mul ((show ContDiff ℝ ∞ (fun z : X => z i * z j) by fun_prop).sub
        ((contDiff_id.norm_sq ℝ).div_const _))
    · fun_prop
  support i j := by
    apply Subset.trans _ (density_support d)
    apply closure_mono
    exact Function.support_subset_iff'.mpr fun z hz => by
      simp only [scalarProfile, Matrix.of_apply, Function.notMem_support.mp hz, zero_mul]

theorem scalarProfile_symm (d : Dir) (z : X) : (scalarProfile d z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, scalarProfile, Matrix.of_apply, mul_comm (z j) (z i), eq_comm]

theorem scalarProfile_pair (d : Dir) (z : X) (A : Matrix3) :
    matrixPair (scalarProfile d z) A =
      density d z * ((∑ i, ∑ j, z i * z j * A i j) - ‖z‖ ^ 2 / 2 * A.trace) := by
  simp only [matrixPair, scalarProfile, Matrix.of_apply, mul_assoc, sub_mul, ite_mul, zero_mul,
    mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Fintype.sum_ite_eq, Matrix.trace, Matrix.diag_apply,
    Finset.mul_sum]

theorem scalarProfile_LStar (d : Dir) (hh : ContDiff ℝ ∞ h) (z x : X) :
    matrixPair (scalarProfile d z) (LStar h x) =
      density d z * directional [z,z] h x := by
  rw [scalarProfile_pair, LStar_trace, second_expansion hh]
  simp only [LStar, Matrix.of_apply, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq, ← Finset.sum_mul, ← sq, ← EuclideanSpace.real_norm_sq_eq]
  ring

/-- Scalar-to-symmetric-matrix kernel of order two. -/
def K₂ (d : Dir) (x : X) : ℝ →ₗ[ℝ] Matrix3 :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (matrixRay (-2) (scalarProfile d) x)

theorem K₂_apply (d : Dir) (x : X) (c : ℝ) :
    K₂ d x c = c • matrixRay (-2) (scalarProfile d) x := rfl

theorem K₂_symm (d : Dir) (x : X) (c : ℝ) : (K₂ d x c).IsSymm := by
  rw [K₂_apply]
  exact (matrixRay_symm (scalarProfile_symm d) _ _).smul c

theorem K₂_pairing (d : Dir) (hh : ContDiff ℝ ∞ h) (hk : HasCompactSupport h) :
    Integrable (fun x => matrixPair (K₂ d x 1) (LStar h x)) ∧
    (∫ x, matrixPair (K₂ d x 1) (LStar h x)) = h 0 := by
  have hJ (i j) := (LStar_smooth hh i j).continuous
  have hB := scalarProfile_compact d
  have hi := matrixProduct_integrable hB hJ (LStar_compact hk) 1
  obtain ⟨hl, he⟩ := matrixRay_pairing hB hJ (LStar_compact hk) (by norm_num : (-2 : ℤ) + 3 = (↑(1 : ℕ)))
  simp only [K₂_apply, one_smul]
  refine ⟨hl, he.trans ?_⟩
  rw [integral_prod_symm _ hi]
  have H (z : X) : (∫ t, matrixProduct 1 (scalarProfile d) (LStar h) (t, z) ∂positiveLine) =
      density d z * h 0 := by
    simp only [matrixProduct, pow_one, scalarProfile_LStar d hh,
      mul_left_comm _ (density d z), integral_const_mul]
    by_cases hz : density d z = 0
    · simp [hz]
    have h₀ := (norm_bounds (mem_closedBall_iff_norm.mp
      (density_support d (subset_tsupport _ hz)))).1
    rw [(ray_two_three hh hk h₀).1]
  simp_rw [H]
  rw [integral_mul_const, density_mass, one_mul]

end Curvature.Extension.Radial
