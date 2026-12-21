import Curvature.Initial.ForcedStrip.Data
import Curvature.Tensor.Derivative.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Ambient tensor components on the incoming strip

Item (S4) of `st:initial-angular:setting`. The two ordered words
record the vector and covector slots respectively. The metric
frame acts on covectors and its dual acts on vectors. Empty
words give the scalar convention.
-/

open Filter Matrix Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology Kronecker
noncomputable section

namespace Curvature.Initial.ForcedStrip
open RicciCoordinates (Mat)

abbrev Slot (r t : ℕ) := (Fin r → Fin 3) × (Fin t → Fin 3)
abbrev AmbientTensor (r t : ℕ) := EuclideanSpace ℝ (Slot r t)

namespace Norms
open Tensor (powerMatrix powerMatrix_mul)
open Continuity (invRoot invRoot_sq invRoot_pos)
variable {r t : ℕ}

def matrix (r t : ℕ) (A B : Mat 3) : Matrix (Slot r t) (Slot r t) ℝ :=
  powerMatrix r A ⊗ₖ powerMatrix t B

def change (A B : Mat 3) (f : AmbientTensor r t) : AmbientTensor r t :=
  WithLp.toLp 2 (matrix r t A B *ᵥ f.ofLp)

open scoped MatrixOrder in
def dual (G : Mat 3) := CFC.sqrt G

def length (G : Mat 3) (f : AmbientTensor r t) := ‖change (dual G) (invRoot G) f‖

theorem length_nonneg (G : Mat 3) (f : AmbientTensor r t) : 0 ≤ length G f := norm_nonneg _

theorem matrix_apply (A B : Mat 3) (I J : Slot r t) :
    matrix r t A B I J = (∏ i, A (I.1 i) (J.1 i)) * ∏ j, B (I.2 j) (J.2 j) := rfl

theorem matrix_mul (r t : ℕ) (A B C D : Mat 3) :
    matrix r t (A*C) (B*D) = matrix r t A B * matrix r t C D := by
  rw [matrix,powerMatrix_mul,powerMatrix_mul,mul_kronecker_mul]
  rfl

theorem matrix_one (r t : ℕ) : matrix r t 1 1 = 1 := by
  rw [matrix,Tensor.powerMatrix_one,Tensor.powerMatrix_one,one_kronecker_one]

theorem matrix_transpose (r t : ℕ) (A B : Mat 3) :
    (matrix r t A B)ᵀ = matrix r t Aᵀ Bᵀ := rfl

theorem change_apply (A B : Mat 3) (f : AmbientTensor r t) (I : Slot r t) :
    change A B f I = ∑ J, matrix r t A B I J * f J := rfl

theorem change_change (A B C D : Mat 3) (f : AmbientTensor r t) :
    change A B (change C D f) = change (A*C) (B*D) f := by
  simp only [change,WithLp.ofLp_toLp,mulVec_mulVec,matrix_mul]

theorem change_one (f : AmbientTensor r t) : change 1 1 f = f := by
  simp only [change,matrix_one,one_mulVec,WithLp.toLp_ofLp]

open scoped MatrixOrder in
theorem length_sq {G : Mat 3} (hg : G.PosDef) (f : AmbientTensor r t) :
    length G f ^ 2 = f.ofLp ⬝ᵥ (matrix r t G G⁻¹ *ᵥ f.ofLp) := by
  have hd : (dual G)ᵀ * dual G = G := by
    have hh := isHermitian_iff_isSymm.mp
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
    rw [dual,hh.eq,← sq,CFC.sq_sqrt G hg.posSemidef.nonneg]
  have hi : (invRoot G)ᵀ * invRoot G = G⁻¹ := by
    rw [(isHermitian_iff_isSymm.mp (invRoot_pos hg).isHermitian).eq,← sq,invRoot_sq hg]
  have he : (matrix r t (dual G) (invRoot G))ᵀ * matrix r t (dual G) (invRoot G) =
      matrix r t G G⁻¹ := by rw [matrix_transpose,← matrix_mul,hd,hi]
  rw [← he,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
  rw [length,← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rfl

open scoped MatrixOrder in
@[simp] theorem length_one (f : AmbientTensor r t) : length 1 f = ‖f‖ := by
  simp [length,dual,change_one]

end Norms
end Curvature.Initial.ForcedStrip
