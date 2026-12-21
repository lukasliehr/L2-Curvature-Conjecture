import Curvature.Heat.Plane.Coframe

/-!
# The one-form metric in complex coordinates

Definition 22.10(1)–(3) (`st:heat-a:plane`). Contract the two covariant
slots with the inverse matrix. The comparison with coordinate length
has exactly the same constants in every finite-dimensional output.
-/

open Matrix
open scoped Matrix ComplexConjugate
noncomputable section

namespace Curvature.Heat.Plane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Rows (E : Type*) := PiLp 2 (fun _ : Fin 2 => E)

/-- Change of a covariant slot by a real matrix. -/
def transform (A : Mat) : (Fin 2 → E) →ₗ[ℂ] (Fin 2 → E) where
  toFun z i := ∑ j, (A i j : ℂ) • z j
  map_add' z w := by ext i; simp [smul_add,Finset.sum_add_distrib]
  map_smul' a z := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem transform_mul (A B : Mat) (z : Fin 2 → E) :
    transform A (transform B z) = transform (A * B) z := by
  funext i
  simp only [transform,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_apply,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.smul_sum,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]

@[simp] theorem transform_one (z : Fin 2 → E) : transform 1 z = z := by
  funext i
  simp [transform,Matrix.one_apply]

namespace Comparable

variable {c : ℝ} (P : Comparable c)

/-- Orthonormal coordinates on the form slot. -/
def orthogonal (x : X) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (Fin 2 → E) ≃ₗ[ℂ] Rows E where
  toFun z := WithLp.toLp 2 (transform (P.read x) z)
  invFun z := transform (P.coframe x) z.ofLp
  left_inv z := by simp [transform_mul,P.coframe_read]
  right_inv z := by simp [transform_mul,P.read_coframe]
  map_add' z w := by rw [map_add]; rfl
  map_smul' a z := by rw [map_smul]; rfl

def formPair (x : X) (z w : Fin 2 → E) : ℂ :=
  ∑ i, ∑ j, ((P.matrix x)⁻¹ i j : ℂ) * inner ℂ (w j) (z i)

theorem scalar_pair (x : X) (z w : Fin 2 → ℂ) :
    P.formPair x z w = ∑ i, ∑ j, ((P.matrix x)⁻¹ i j : ℂ) * (z i * conj (w j)) := by
  simp only [formPair,RCLike.inner_apply]

theorem tensor_pair (x : X) (z w : Fin 2 → ℂ) (u v : E) :
    P.formPair x (fun i => z i • u) (fun j => w j • v) =
      P.formPair x z w * inner ℂ v u := by
  rw [P.scalar_pair,formPair]
  simp only [inner_smul_left,inner_smul_right,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem orthogonal_pair (x : X) (z w : Fin 2 → E) :
    inner ℂ (P.orthogonal x E w) (P.orthogonal x E z) = P.formPair x z w := by
  rw [PiLp.inner_apply,formPair,← P.read_gram]
  simp only [orthogonal,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
    WithLp.ofLp_toLp,transform,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem orthogonal_length (x : X) (z : Fin 2 → E) :
    ‖P.orthogonal x E z‖ ^ 2 = (P.formPair x z z).re := by
  rw [← P.orthogonal_pair, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- Two real inverse estimates give precisely the complex covector estimate. -/
theorem scalar_comparison (x : X) (z : Fin 2 → ℂ) :
    c⁻¹ * (∑ i, ‖z i‖ ^ 2) ≤ (P.formPair x z z).re ∧
    (P.formPair x z z).re ≤ c * ∑ i, ‖z i‖ ^ 2 := by
  let u : X := WithLp.toLp 2 fun i => (z i).re
  let v : X := WithLp.toLp 2 fun i => (z i).im
  have hn : ∑ i, ‖z i‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [u,v,sq]
  have hp : (P.formPair x z z).re = u.ofLp ⬝ᵥ (P.matrix x)⁻¹ *ᵥ u.ofLp +
      v.ofLp ⬝ᵥ (P.matrix x)⁻¹ *ᵥ v.ofLp := by
    rw [P.scalar_pair]
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Complex.re_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [u,v,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im]
    ring
  rw [hn,hp,mul_add,mul_add]
  have hu := (P.det_and_inverse x).2 u
  have hv := (P.det_and_inverse x).2 v
  exact ⟨add_le_add hu.1 hv.1,add_le_add hu.2 hv.2⟩

theorem form_comparison [FiniteDimensional ℂ E] (x : X) (z : Fin 2 → E) :
    c⁻¹ * (∑ i, ‖z i‖ ^ 2) ≤ ‖P.orthogonal x E z‖ ^ 2 ∧
    ‖P.orthogonal x E z‖ ^ 2 ≤ c * ∑ i, ‖z i‖ ^ 2 := by
  let e := stdOrthonormalBasis ℂ E
  let f (k) (i : Fin 2) := inner ℂ (e k) (z i)
  have hn : ∑ i, ‖z i‖ ^ 2 = ∑ k, ∑ i, ‖f k i‖ ^ 2 := by
    rw [Finset.sum_comm (f := fun k i => ‖f k i‖ ^ 2)]
    exact Finset.sum_congr rfl fun i _ => (e.sum_sq_norm_inner_right (z i)).symm
  have hp : P.formPair x z z = ∑ k, P.formPair x (f k) (f k) := by
    simp only [formPair]
    rw [Finset.sum_comm (f := fun k i => ∑ j, ((P.matrix x)⁻¹ i j : ℂ) *
      inner ℂ (f k j) (f k i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (f := fun k j => ((P.matrix x)⁻¹ i j : ℂ) *
      inner ℂ (f k j) (f k i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum,← e.sum_inner_mul_inner (z j) (z i)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by simp only [RCLike.inner_apply',f,inner_conj_symm]
  rw [P.orthogonal_length,hp,Complex.re_sum,hn,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ => (P.scalar_comparison x (f k)).1,
    Finset.sum_le_sum fun k _ => (P.scalar_comparison x (f k)).2⟩

end Comparable
end Curvature.Heat.Plane
