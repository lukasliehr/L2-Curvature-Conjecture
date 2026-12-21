import Curvature.Analysis.CalderonZygmund.Setting.Hessian
import Curvature.Analysis.MatrixEstimates

/-!
# Real and complex matrix conventions for localization

Definition 11.26 (`st:cz-b:setting`), item (1). The coefficient
contraction is bilinear even over ℂ. The array norm is the
Frobenius norm, including on complex Hessians.
-/

open Filter MeasureTheory FourierTransform Metric Set
open scoped ENNReal ContDiff Topology SchwartzMap LineDeriv Real ComplexConjugate
noncomputable section

namespace Curvature.Elliptic.CZ
open Sobolev (Domain L2Class pairing axis)

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]

abbrev Mat (d : ℕ) (𝕜 : Type*) := Matrix (Fin d) (Fin d) 𝕜

def matrixArray (A : Mat d 𝕜) : EuclideanSpace 𝕜 (Fin d × Fin d) :=
  WithLp.toLp 2 fun k => A k.1 k.2

theorem matrix_sq (A : Mat d 𝕜) :
    ‖A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

theorem matrixArray_norm (A : Mat d 𝕜) : ‖matrixArray A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,matrix_sq]
  rfl

theorem matrix_pack (u : Fin 3 → Fin 3 → X → ℂ) (x : X) :
    matrixArray (Matrix.of fun i j => u i j x) = pack u x := rfl

def contract (A B : Mat d 𝕜) := ∑ i, ∑ j, A i j * B i j

theorem contract_le (A B : Mat d 𝕜) : ‖contract A B‖ ≤ ‖A‖ * ‖B‖ := by
  let f (k : Fin d × Fin d) := A k.1 k.2
  let g (k : Fin d × Fin d) := B k.1 k.2
  have he : contract A B = ∑ k, f k * g k := (Fintype.sum_prod_type (fun k => f k * g k)).symm
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,matrix_sq,matrix_sq]
  simpa only [Fintype.sum_prod_type,f,g] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => ‖f k‖) (fun k => ‖g k‖)

theorem contract_real_le (A : Mat d ℝ) (B : Mat d 𝕜) :
    ‖∑ i, ∑ j, A i j • B i j‖ ≤ ‖A‖ * ‖B‖ := by
  have he := contract_le (A.map (RCLike.ofReal : ℝ → 𝕜)) B
  rw [Matrix.frobenius_norm_map_eq _ _ (fun x => RCLike.norm_ofReal x)] at he
  simpa only [contract,Matrix.map_apply,RCLike.real_smul_eq_coe_mul] using he

def matrixOperator (A : Mat d 𝕜) :
    EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  A.toEuclideanLin.toContinuousLinearMap

theorem matrixOperator_le (A : Mat d 𝕜) : ‖matrixOperator A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,matrix_sq,Finset.sum_mul,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖∑ j, A i j * x j‖ ^ 2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- All eigenvalues in the original closed interval, including repeated ones. -/
def Sym (d : ℕ) (lam Λ : ℝ) : Set (Mat d ℝ) :=
  {A | ∃ h : A.IsHermitian, ∀ i, h.eigenvalues i ∈ Icc lam Λ}

variable {A : Mat d ℝ} {lam Λ : ℝ}

theorem mem_Sym_iff :
    A ∈ Sym d lam Λ ↔ A.IsSymm ∧ ∀ v : Domain d,
      lam * ‖v‖^2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ Λ * ‖v‖^2 := by
  constructor
  · rintro ⟨h,hh⟩
    refine ⟨isHermitian_iff_isSymm.mp h,fun v => ?_⟩
    let e := h.eigenvectorBasis
    have he : ‖v‖^2 = ∑ i, ⟪e i,v⟫^2 := by
      simpa only [Real.norm_eq_abs,sq_abs] using (e.sum_sq_norm_inner_right v).symm
    rw [matrix_eigen_sum A e h.eigenvalues h.mulVec_eigenvectorBasis,he,
      Finset.mul_sum,Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hh i).1 (sq_nonneg _),
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hh i).2 (sq_nonneg _)⟩
  · rintro ⟨hs,hv⟩
    have h := isHermitian_iff_isSymm.mpr hs
    refine ⟨h,fun i => ?_⟩
    let e := h.eigenvectorBasis
    have he : A.toEuclideanLin (e i) = h.eigenvalues i • e i := by
      change WithLp.toLp 2 (A *ᵥ (e i).ofLp) = _
      rw [h.mulVec_eigenvectorBasis]
      rfl
    have hh := hv (e i)
    rw [matrix_form_inner,he,real_inner_smul_right,real_inner_self_eq_norm_sq,
      e.orthonormal.1 i,one_pow,mul_one,mul_one,mul_one] at hh
    exact hh

theorem spectral_size (h : A ∈ Sym d lam Λ) (hp : 0 < lam) (hΛ : lam ≤ Λ) :
    ‖A‖^2 ≤ d*Λ^2 ∧ ‖euclideanOperator A⁻¹‖ ≤ lam⁻¹ := by
  obtain ⟨hs,hg⟩ := mem_Sym_iff.mp h
  obtain ⟨⟨e,l,he,ha,_,_⟩,hd,_⟩ := positive_matrix_bounds hs hp hΛ hg
  constructor
  · rw [matrix_basis_sum A e]
    have hb (i : Fin d) : ‖euclideanOperator A (e i)‖^2 ≤ Λ^2 := by
      rw [euclideanOperator_apply,ha]
      change ‖l i • e i‖^2 ≤ _
      have ht := hp.trans_le (he i).1
      rw [norm_smul,Real.norm_of_nonneg ht.le,e.orthonormal.1 i,mul_one]
      exact pow_le_pow_left₀ ht.le (he i).2 _
    exact (Finset.sum_le_sum (fun i _ => hb i)).trans_eq (by simp)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    let v := euclideanOperator A⁻¹ x
    have hu := isUnit_iff_ne_zero.mpr ((pow_pos hp d).trans_le hd.1).ne'
    have he : A.toEuclideanLin v = x := by
      change euclideanOperator A (euclideanOperator A⁻¹ x) = x
      rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv A hu,euclideanOperator_one]
    have hl := (hg v).1
    rw [matrix_form_inner,he] at hl
    change ‖v‖ ≤ _
    rcases (norm_nonneg v).eq_or_lt with hz | hv
    · rw [← hz]; positivity
    rw [le_inv_mul_iff₀ hp]
    exact (mul_le_mul_iff_right₀ hv).mp
      ((show ‖v‖ * (lam * ‖v‖) = lam * ‖v‖^2 by ring).trans_le
        (hl.trans (real_inner_le_norm v x)))

end Curvature.Elliptic.CZ
