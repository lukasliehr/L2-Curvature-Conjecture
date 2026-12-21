import Mathlib.Analysis.Matrix.Order
import Curvature.Analysis.PositiveMatrix

/-!
# Multiplicative comparison of tensor-product matrices

Step 1 of `st:fd204-2:weighted-data`. Tensor the lower and upper
comparisons using positivity of the Kronecker product. The factors
multiply exactly. This argument works for arbitrary finite index
types and arbitrary arrays of entries.
-/

open Matrix
open scoped Kronecker
noncomputable section

namespace Curvature.Restart.Exterior.Comparison

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} {l u m v : ℝ}

/-- The two semidefinite differences record the same inequalities
as the original quadratic bounds. -/
structure Bounds (A : Matrix ι ι ℝ) (l u : ℝ) : Prop where
  left : 0 ≤ l
  right : 0 ≤ u
  lower : (A - l • (1 : Matrix ι ι ℝ)).PosSemidef
  upper : (u • (1 : Matrix ι ι ℝ) - A).PosSemidef

omit [Fintype ι] in
theorem scalar_identity {a : ℝ} (ha : 0 ≤ a) : (a • (1 : Matrix ι ι ℝ)).PosSemidef :=
  PosSemidef.one.smul ha

omit [Fintype ι] in
theorem Bounds.nonneg (h : Bounds A l u) : A.PosSemidef := by
  simpa only [sub_add_cancel] using h.lower.add (scalar_identity h.left)

omit [DecidableEq ι] [DecidableEq κ] in
theorem product_difference {A' : Matrix ι ι ℝ} {B' : Matrix κ κ ℝ}
    (hA : (A-A').PosSemidef) (hB : (B-B').PosSemidef)
    (hp : A'.PosSemidef) (hq : B.PosSemidef) :
    (A ⊗ₖ B - A' ⊗ₖ B').PosSemidef := by
  have he : A ⊗ₖ B - A' ⊗ₖ B' = (A-A') ⊗ₖ B + A' ⊗ₖ (B-B') := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,kroneckerMap_apply]
    ring
  rw [he]
  exact (hA.kronecker hq).add (hp.kronecker hB)

theorem Bounds.product (hA : Bounds A l u) (hB : Bounds B m v) :
    Bounds (A ⊗ₖ B) (l*m) (u*v) := by
  refine ⟨mul_nonneg hA.left hB.left,mul_nonneg hA.right hB.right,?_,?_⟩
  · have h := product_difference hA.lower hB.lower (scalar_identity hA.left) hB.nonneg
    rwa [smul_kronecker,kronecker_smul,one_kronecker_one,smul_smul] at h
  · have h := product_difference hA.upper hB.upper hA.nonneg (scalar_identity hB.right)
    rwa [smul_kronecker,kronecker_smul,one_kronecker_one,smul_smul] at h

theorem quad_smul (x : ι → ℝ) (a : ℝ) :
    x ⬝ᵥ (a • (1 : Matrix ι ι ℝ)) *ᵥ x = a * ∑ i, x i ^ 2 := by
  rw [smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
  simp only [dotProduct,sq]

theorem of_quad (hs : A.IsSymm) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hq : ∀ x : ι → ℝ, l * (∑ i, x i ^ 2) ≤ x ⬝ᵥ A *ᵥ x ∧
      x ⬝ᵥ A *ᵥ x ≤ u * (∑ i, x i ^ 2)) : Bounds A l u := by
  have he := Matrix.isHermitian_iff_isSymm.mpr hs
  refine ⟨hl,hu,?_,?_⟩
  · apply PosSemidef.of_dotProduct_mulVec_nonneg
      (he.sub (scalar_identity hl).isHermitian)
    intro x
    rw [star_trivial,sub_mulVec,dotProduct_sub,quad_smul]
    exact sub_nonneg.mpr (hq x).1
  · apply PosSemidef.of_dotProduct_mulVec_nonneg
      ((scalar_identity hu).isHermitian.sub he)
    intro x
    rw [star_trivial,sub_mulVec,dotProduct_sub,quad_smul]
    exact sub_nonneg.mpr (hq x).2

def contract (A : Matrix ι ι ℝ) (x : ι → ℝ) :=
  ∑ i, ∑ j, A i j * x i * x j

omit [DecidableEq ι] in
theorem contract_eq (A : Matrix ι ι ℝ) (x : ι → ℝ) : contract A x = x ⬝ᵥ A *ᵥ x := by
  simp only [contract,dotProduct,mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Bounds.quad (h : Bounds A l u) (x : ι → ℝ) :
    l * (∑ i, x i ^ 2) ≤ contract A x ∧ contract A x ≤ u * (∑ i, x i ^ 2) := by
  have hl := h.lower.dotProduct_mulVec_nonneg x
  have hu := h.upper.dotProduct_mulVec_nonneg x
  rw [star_trivial,sub_mulVec,dotProduct_sub,quad_smul] at hl hu
  rw [contract_eq]
  exact ⟨sub_nonneg.mp hl,sub_nonneg.mp hu⟩

end Curvature.Restart.Exterior.Comparison
