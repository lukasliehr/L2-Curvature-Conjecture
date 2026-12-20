import Curvature.Tensor.Metric
import Curvature.LinearAlgebra.Diagonal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pointwise metric pairing on mixed tensors

Definition 10.13(2) (`st:geometry:metric-def`). The metric lowering map
`L` is a linear equivalence from vectors to covectors. We use `L` on
the first tensor's vectors and its inverse on the second tensor's
covectors. All contractions are canonical before a basis is chosen.
-/

open Module TensorProduct PiTensorProduct
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r s : ℕ}
    {L : V ≃ₗ[ℝ] Dual ℝ V}

/-- Vector factors paired by the metric and covector factors paired by
the inverse metric, with all `r+s` slots in their original order. -/
def metricPair (L : V ≃ₗ[ℝ] Dual ℝ V) (r s : ℕ) :
    LinearMap.BilinForm ℝ (Tensor V r s) :=
  let up := (TensorPower.pairingDual ℝ V r).comp
    (PiTensorProduct.map fun _ : Fin r => L.toLinearMap)
  let down := (TensorPower.pairingDual ℝ V s).compl₂
    (PiTensorProduct.map fun _ : Fin s => L.symm.toLinearMap)
  TensorProduct.curry ((TensorProduct.lid ℝ ℝ).toLinearMap ∘ₗ
    TensorProduct.map (TensorProduct.lift up) (TensorProduct.lift down) ∘ₗ
    (tensorTensorTensorComm ℝ _ _ _ _).toLinearMap)

theorem metricPair_elementary (L : V ≃ₗ[ℝ] Dual ℝ V)
    (u v : Fin r → V) (α β : Fin s → Dual ℝ V) :
    metricPair L r s (elementary u α) (elementary v β) =
      (∏ i, L (u i) (v i)) * ∏ j, α j (L.symm (β j)) := by
  simp [metricPair, elementary, PiTensorProduct.map_tprod]

def metricNorm (L : V ≃ₗ[ℝ] Dual ℝ V) (F : Tensor V r s) : ℝ :=
  Real.sqrt (metricPair L r s F F)

/-- Scalar multiplication, even in a zero-dimensional fibre. -/
theorem metricPair_scalar (L : V ≃ₗ[ℝ] Dual ℝ V) (F G : Tensor V 0 0) :
    metricPair L 0 0 F G = scalarEquiv V F * scalarEquiv V G := by
  let e : Tensor V 0 0 := elementary Fin.elim0 Fin.elim0
  have he (H : Tensor V 0 0) : H = scalarEquiv V H • e := by
    apply (scalarEquiv V).injective
    simp [e]
  conv_lhs => rw [he F, he G]
  simp [e, metricPair_elementary, mul_comm]

theorem metricNorm_scalar (L : V ≃ₗ[ℝ] Dual ℝ V) (F : Tensor V 0 0) :
    metricNorm L F = |scalarEquiv V F| := by
  rw [metricNorm, metricPair_scalar, ← sq, Real.sqrt_sq_eq_abs]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ V}

/-- Full expansion on the two product bases. -/
theorem metricPair_expansion (L : V ≃ₗ[ℝ] Dual ℝ V) (b : Basis ι ℝ V) (F G : Tensor V r s) :
    metricPair L r s F G = ∑ I : Index ι r s, ∑ J : Index ι r s,
      components b r s F I * components b r s G J *
        metricPair L r s (basis b r s I) (basis b r s J) := by
  conv_lhs => rw [← (basis b r s).sum_repr F, ← (basis b r s).sum_repr G]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc, components, Basis.equivFun_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem metricPair_basis (L : V ≃ₗ[ℝ] Dual ℝ V) (b : Basis ι ℝ V)
    (I J : Index ι r s) :
    metricPair L r s (basis b r s I) (basis b r s J) =
      (∏ i, L (b (I.1 i)) (b (J.1 i))) *
      ∏ j, b.dualBasis (I.2 j) (L.symm (b.dualBasis (J.2 j))) := by
  obtain ⟨i, j⟩ := I
  obtain ⟨k, l⟩ := J
  rw [basis_apply, basis_apply, metricPair_elementary]
  rfl

theorem metricPair_ortho_basis (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (I J : Index ι r s) :
    metricPair L r s (basis b r s I) (basis b r s J) = if I = J then 1 else 0 := by
  have h (i : ι) : L.symm (b.dualBasis i) = b i := by
    apply L.injective
    rw [L.apply_symm_apply]
    apply b.ext
    intro j
    rw [hb, Basis.dualBasis_apply_self]
    simp [eq_comm]
  rw [metricPair_basis]
  simp only [h, hb, Basis.dualBasis_apply_self, Fintype.prod_ite_zero, Finset.prod_const_one,
    ← funext_iff, Prod.ext_iff]
  by_cases h₁ : I.1 = J.1 <;> by_cases h₂ : I.2 = J.2 <;> simp [h₁, h₂, Ne.symm]

/-- In an orthonormal basis the complete contraction is the dot product. -/
theorem metricPair_ortho (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (F G : Tensor V r s) :
    metricPair L r s F G = ∑ I, components b r s F I * components b r s G I := by
  rw [metricPair_expansion L b]
  simp only [metricPair_ortho_basis hb, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]

/-- The resulting norm is the ordinary Euclidean length of the entire array. -/
theorem metricNorm_ortho (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (F : Tensor V r s) :
    metricNorm L F = ‖(WithLp.toLp 2 (components b r s F) : EuclideanSpace ℝ (Index ι r s))‖ := by
  rw [metricNorm, metricPair_ortho hb, ← Real.sqrt_sq (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq]
  simp only [sq]

/-- Coordinate formula with one copy of the metric per upper index and
one copy of the inverse metric per lower index. -/
theorem metricPair_components (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (hs : ∀ u v, L u v = L v u) (F G : Tensor V r s) :
    let M := Matrix.of fun i j => L (b i) (b j)
    metricPair L r s F G = ∑ I : Index ι r s, ∑ J : Index ι r s,
      components b r s F I * components b r s G J *
        ((∏ i, M (I.1 i) (J.1 i)) * ∏ j, M⁻¹ (I.2 j) (J.2 j)) := by
  rw [metricPair_expansion L b]
  simp only [metricPair_basis, inverse_entry b L hs, Matrix.of_apply]

theorem metricPair_positive (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    {F : Tensor V r s} (hF : F ≠ 0) : 0 < metricPair L r s F F := by
  rw [metricPair_ortho hb]
  obtain ⟨I, hI⟩ := Function.ne_iff.mp
    (show components b r s F ≠ 0 by simpa using hF)
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨I, Finset.mem_univ _, mul_self_pos.mpr hI⟩

theorem metricNorm_properties (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (F G : Tensor V r s) (c : ℝ) :
    (metricNorm L F = 0 ↔ F = 0) ∧
    metricNorm L (F + G) ≤ metricNorm L F + metricNorm L G ∧
    metricNorm L (c • F) = |c| * metricNorm L F := by
  simp only [metricNorm_ortho hb, map_add, map_smul, WithLp.toLp_add, WithLp.toLp_smul]
  refine ⟨?_, norm_add_le _ _, ?_⟩
  · simp
  · rw [norm_smul, Real.norm_eq_abs]

theorem metricPair_riemannian [FiniteDimensional ℝ V]
    (hs : ∀ u v, L u v = L v u) (hp : ∀ v, v ≠ 0 → 0 < L v v) (r s : ℕ) :
    (∀ F G, metricPair L r s F G = metricPair L r s G F) ∧
    (∀ F, F ≠ 0 → 0 < metricPair L r s F F) := by
  obtain ⟨b, hb⟩ := exists_ortho_frame (B := L.toLinearMap) hs hp rfl
  have he (i j) : L (b i) (b j) = if i = j then 1 else 0 := hb i j
  refine ⟨fun F G => ?_, fun _ h => metricPair_positive he h⟩
  rw [metricPair_ortho he, metricPair_ortho he]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Curvature.Tensor
