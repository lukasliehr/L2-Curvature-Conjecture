import Curvature.Einstein.Signature
import Curvature.Einstein.Extrema

/-!
# The null ellipsoid and its dual estimate

For `st:einstein-b:cone-speed`, eliminate the first component in
the inverse matrix equation. The resulting translated ellipsoid
also bounds vectors on its inside. The dual Cauchy–Schwarz inequality
is obtained by testing the inverse spatial form on a linear combination.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.ConeSpeed

def a (z : Sym 4) := -(z.val⁻¹ 0 0)
def b (z : Sym 4) := row z.val⁻¹
def c (z : Sym 4) := spatial z.val⁻¹
def S (z : Sym 4) := schur z.val⁻¹

def shift (z : Sym 4) := (a z)⁻¹ • b z

def velocityForm (z : Sym 4) (u : SpatialVector) : ℝ :=
  prepend 1 u.ofLp ⬝ᵥ z.val *ᵥ prepend 1 u.ofLp

def directionForm (z : Sym 4) (ω : SpatialVector) : ℝ :=
  ω.ofLp ⬝ᵥ S z *ᵥ ω.ofLp

variable {z : Sym 4} {u ω : SpatialVector}

theorem a_pos (hz : z ∈ admissible) : 0 < a z := neg_pos.mpr hz.2.1

theorem S_pos (hz : z ∈ admissible) : (S z).PosDef :=
  schur_positive hz.2.1 hz.2.2

theorem c_pos (hz : z ∈ admissible) : (c z).PosDef := hz.2.2

theorem direction_pos (hz : z ∈ admissible) (hω : ‖ω‖ = 1) : 0 < directionForm z ω := by
  have hn : ω.ofLp ≠ 0 := by
    intro he
    have H : ω = 0 := WithLp.ofLp_injective 2 he
    rw [H,norm_zero] at hω
    exact zero_ne_one hω
  simpa only [star_trivial,directionForm] using (S_pos hz).dotProduct_mulVec_pos hn

theorem direction_eq (z : Sym 4) (ω : SpatialVector) :
    directionForm z ω = ω.ofLp ⬝ᵥ c z *ᵥ ω.ofLp + (a z)⁻¹ * (b z ⬝ᵥ ω.ofLp)^2 := by
  rw [directionForm,S,schur_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,
    dotProduct_comm ω.ofLp (row z.val⁻¹)]
  unfold a b c
  ring

theorem ellipsoid (hz : z ∈ admissible) (u : SpatialVector) :
    velocityForm z u = -(a z)⁻¹ +
      (u.ofLp + shift z) ⬝ᵥ (S z)⁻¹ *ᵥ (u.ofLp + shift z) := by
  let v := z.val *ᵥ prepend 1 u.ofLp
  have hs : Fin.tail v = (S z)⁻¹ *ᵥ (u.ofLp + shift z) := by
    simpa only [mul_one,v,S,shift,a,b] using inverse_spatial_action (symm z) hz.1 hz.2.1 hz.2.2 1 u.ofLp
  have he : z.val⁻¹ 0 0 * v 0 + b z ⬝ᵥ Fin.tail v = 1 := (solve (symm z) hz.1 1 u.ofLp).1
  have hv : v 0 = -(a z)⁻¹ + (a z)⁻¹ * (b z ⬝ᵥ Fin.tail v) := by
    rw [a]
    have hn := hz.2.1.ne
    field_simp
    linear_combination he
  change prepend 1 u.ofLp ⬝ᵥ v = _
  conv_lhs => rhs; rw [← prepend_eta v]
  rw [prepend_dot,one_mul,hv,← hs,add_dotProduct,shift,smul_dotProduct,smul_eq_mul]
  ring

theorem schur_factorization (hz : z ∈ admissible) :
    let L := (shear (-(shift z)))ᵀ
    z.val⁻¹ = Lᵀ * block (-(a z)) 0 0 (S z) * L := by
  dsimp only
  have ha := (a_pos hz).ne'
  have hb : (-(a z)) • -(shift z) = b z := by
    rw [shift,neg_smul,smul_neg,neg_neg,smul_inv_smul₀ ha]
  have hc : vecMulVec (-(shift z)) (b z) + S z = c z := by
    change vecMulVec (-(shift z)) (b z) + (c z + (a z)⁻¹ • vecMulVec (b z) (b z)) = c z
    rw [shift,neg_vecMulVec,smul_vecMulVec,add_left_comm,neg_add_cancel,add_zero]
  have he : z.val⁻¹ = block (-(a z)) (b z) (b z) (c z) := by
    rw [a,neg_neg]
    exact (block_eq (symm z).inv).symm
  rw [transpose_transpose,Matrix.mul_assoc,shear,block_transpose,block_mul]
  rw [neg_vecMulVec] at hc
  simp [block_mul,hb,hc,he]

/-- Positivity of the inverse form bounds the pairing with a covector. -/
theorem dual_estimate {Q : Mat 3} (hQ : Q.PosDef) (x y : Vec 3)
    (hy : 0 < y ⬝ᵥ Q *ᵥ y) :
    (y ⬝ᵥ x)^2 ≤ (y ⬝ᵥ Q *ᵥ y) * (x ⬝ᵥ Q⁻¹ *ᵥ x) := by
  let A := y ⬝ᵥ Q *ᵥ y
  let B := y ⬝ᵥ x
  have he (v : Vec 3) : Q⁻¹ *ᵥ Q *ᵥ v = v := by
    rw [mulVec_mulVec,Q.nonsing_inv_mul (Q.isUnit_iff_isUnit_det.mp hQ.isUnit),one_mulVec]
  have hs : (Q *ᵥ y) ⬝ᵥ Q⁻¹ *ᵥ x = y ⬝ᵥ x := by
    rw [dotProduct_mulVec,← mulVec_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hQ.inv.isHermitian).eq,he]
  have ht := hQ.inv.posSemidef.dotProduct_mulVec_nonneg (A • x - B • Q *ᵥ y)
  rw [star_trivial,mulVec_sub,mulVec_smul,mulVec_smul,he,sub_dotProduct,dotProduct_sub,
    dotProduct_sub,smul_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_comm x y,
    dotProduct_comm (Q *ᵥ y) y,hs] at ht
  simp only [smul_eq_mul,A,B] at ht
  apply le_of_mul_le_mul_left _ hy
  linear_combination ht

end Curvature.Einstein.ConeSpeed
