import Curvature.Connection.Buffer
import Curvature.Geometry.MetricDefinitions.Pairing
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Matrix values, mixed tensors and coordinate norms

For `st:coulomb-restart:setting`. Matrices carry the Frobenius inner product, also on the
skew matrices. A mixed tensor with values in `V` is read through the pairing with vectors
of `V`. Its length uses any orthonormal basis of `V` and the metric on every slot. The
coordinate Sobolev norm sums the squares over multi-indices, each counted once.
-/

open MeasureTheory Module
open scoped ENNReal RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Coulomb

open Sobolev (Domain)

abbrev Mat₃ := Matrix (Fin 3) (Fin 3) ℝ

/-- The Frobenius inner product. Its norm is the library's Frobenius norm. -/
scoped instance frobenius : InnerProductSpace ℝ Mat₃ where
  inner A B := ∑ i, ∑ j, A i j * B i j
  norm_sq_eq_re_inner A := by
    rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
    simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
  conj_inner_symm A B := by
    change ∑ i, ∑ j, B i j * A i j = _
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  add_left A B C := by
    simp only [Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  smul_left A B r := by
    simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
    rfl

theorem frobenius_inner (A B : Mat₃) : ⟪A,B⟫ = ∑ i, ∑ j, A i j * B i j := rfl

/-- The skew matrices `so(3)`, with the inner product of the matrix space. -/
def Skew₃ : Submodule ℝ Mat₃ where
  carrier := {A | A.transpose = -A}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change (A + B).transpose = -(A + B)
    rw [Matrix.transpose_add,show A.transpose = -A from hA,show B.transpose = -B from hB,neg_add]
  smul_mem' := by
    intro c A hA
    change (c • A).transpose = -(c • A)
    rw [Matrix.transpose_smul,show A.transpose = -A from hA,smul_neg]

theorem mem_skew₃ {A : Mat₃} : A ∈ Skew₃ ↔ ∀ i j, A j i = -A i j :=
  ⟨fun h i j => congrFun (congrFun h i) j,fun h => Matrix.ext h⟩

/-- Orthogonal matrices of determinant one. -/
abbrev Rotation₃ := Matrix.specialOrthogonalGroup (Fin 3) ℝ

theorem mem_rotation₃ {O : Mat₃} : O ∈ Rotation₃ ↔ O.transpose * O = 1 ∧ O.det = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff,Matrix.mem_orthogonalGroup_iff']

section Mixed

variable {T V : Type*} [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {r s : ℕ}

/-- Mixed tensors of type `(r,s)` with values in `V`, read by pairing the value. -/
abbrev Mixed (T V : Type*) [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (r s : ℕ) := V →ₗ[ℝ] Tensor T r s

/-- The slot pairing, with the inner product of the values. -/
def mixedPair [FiniteDimensional ℝ V] (L : T ≃ₗ[ℝ] Dual ℝ T) (F G : Mixed T V r s) : ℝ :=
  ∑ a, Tensor.metricPair L r s (F (stdOrthonormalBasis ℝ V a)) (G (stdOrthonormalBasis ℝ V a))

def mixedLength [FiniteDimensional ℝ V] (L : T ≃ₗ[ℝ] Dual ℝ T) (F : Mixed T V r s) : ℝ :=
  √(mixedPair L F F)

/-- Every orthonormal basis of the values gives the same pairing. -/
theorem mixedPair_basis [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] (L : T ≃ₗ[ℝ] Dual ℝ T)
    (F G : Mixed T V r s) (w : OrthonormalBasis ι ℝ V) :
    mixedPair L F G = ∑ b, Tensor.metricPair L r s (F (w b)) (G (w b)) := by
  classical
  let v := stdOrthonormalBasis ℝ V
  have he (a) : v a = ∑ b, ⟪w b,v a⟫ • w b := (w.sum_repr' (v a)).symm
  have hs (b c : ι) : ∑ a, ⟪w b,v a⟫ * ⟪w c,v a⟫ = if b = c then 1 else 0 := by
    simp only [fun a => real_inner_comm (v a) (w c)]
    rw [v.sum_inner_mul_inner,w.inner_eq_ite]
  calc mixedPair L F G = ∑ a, ∑ b, ∑ c, (⟪w b,v a⟫ * ⟪w c,v a⟫) *
        Tensor.metricPair L r s (F (w b)) (G (w c)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        change Tensor.metricPair L r s (F (v a)) (G (v a)) = _
        conv_lhs => rw [he a]
        simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
          Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
    _ = ∑ b, ∑ c, (∑ a, ⟪w b,v a⟫ * ⟪w c,v a⟫) *
        Tensor.metricPair L r s (F (w b)) (G (w c)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
    _ = _ := by
        simp only [hs,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- For scalar values this is the metric length. -/
theorem mixedLength_real (L : T ≃ₗ[ℝ] Dual ℝ T) (F : Tensor T r s) :
    mixedLength L (LinearMap.toSpanSingleton ℝ (Tensor T r s) F) = Tensor.metricNorm L F := by
  rw [mixedLength,mixedPair_basis L _ _ (OrthonormalBasis.singleton (Fin 1) ℝ)]
  simp [Tensor.metricNorm]

end Mixed

section Coordinates

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The coordinate norm of `Hᵐ(dx)`, one square for each multi-index. -/
def squareNorm {m : ℕ} (u : Connection.Buffer.H m V) : ℝ :=
  √(∑ α, ‖Connection.Buffer.H.read α u‖ ^ 2)

/-- The array of all ordered coordinate derivatives of order `j`. -/
def ordered (j : ℕ) (u : Domain 3 → V) (x : Domain 3) : PiLp 2 fun _ : Fin j → Fin 3 => V :=
  WithLp.toLp 2 fun J => iteratedFDeriv ℝ j u x fun a => Sobolev.axis (J a)

/-- Its weak version on an open set. -/
def HasOrdered (Ω : TopologicalSpace.Opens (Domain 3)) (j : ℕ) (u : Domain 3 → V)
    (D : Domain 3 → PiLp 2 fun _ : Fin j → Fin 3 => V) : Prop :=
  ∀ J : Fin j → Fin 3, Sobolev.HasWeakDeriv volume Ω (List.ofFn fun a => Sobolev.axis (J a)) u
    fun x => D x J

end Coordinates

end Curvature.Coulomb
