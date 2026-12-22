import Curvature.Geometry.MetricDefinitions.Pairing
import Curvature.Optical.AngularGeometry.Direction

/-!
# Evaluation and pairing of mixed tensors as matrix products

For `st:fm114-1:metric-projection`. The evaluation of a mixed tensor on covectors and vectors and
the metric pairing of two tensors are products of tensor powers of matrices. Their derivatives in
a moving frame follow from the derivative of a tensor power.
-/

open Module Finset Function
open scoped Matrix
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Tensor

section Evaluation

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r s : ℕ}

/-- The evaluation as a multilinear function of the covectors. -/
def evalUpper (z : Fin s → V) (F : Tensor V r s) :
    MultilinearMap ℝ (fun _ : Fin r => Dual ℝ V) ℝ where
  toFun u := evaluate u z F
  map_update_add' u i a b := by
    simp only [evaluate,MultilinearMap.map_update_add,map_add,TensorProduct.map_add_left,
      LinearMap.comp_add,LinearMap.add_apply]
  map_update_smul' u i c a := by
    simp only [evaluate,MultilinearMap.map_update_smul,map_smul,TensorProduct.map_smul_left,
      LinearMap.comp_smul,LinearMap.smul_apply]

/-- The evaluation as a multilinear function of the vectors. -/
def evalLower (u : Fin r → Dual ℝ V) (F : Tensor V r s) :
    MultilinearMap ℝ (fun _ : Fin s => V) ℝ where
  toFun z := evaluate u z F
  map_update_add' z i a b := by
    simp only [evaluate,MultilinearMap.map_update_add,map_add,TensorProduct.map_add_right,
      LinearMap.comp_add,LinearMap.add_apply]
  map_update_smul' z i c a := by
    simp only [evaluate,MultilinearMap.map_update_smul,map_smul,TensorProduct.map_smul_right,
      LinearMap.comp_smul,LinearMap.smul_apply]

variable {ι : Type*} [Fintype ι]

theorem evaluate_upper (u : Fin r → Dual ℝ V) (z : Fin s → V) (F : Tensor V r s) (i : Fin r)
    (c : ι → ℝ) (v : ι → Dual ℝ V) : evaluate (update u i (∑ k, c k • v k)) z F =
      ∑ k, c k * evaluate (update u i (v k)) z F := by
  change evalUpper z F _ = ∑ k, c k * evalUpper z F _
  rw [MultilinearMap.map_update_sum]
  exact sum_congr rfl fun k _ => MultilinearMap.map_update_smul _ _ _ _ _

theorem evaluate_lower (u : Fin r → Dual ℝ V) (z : Fin s → V) (F : Tensor V r s) (j : Fin s)
    (c : ι → ℝ) (v : ι → V) : evaluate u (update z j (∑ k, c k • v k)) F =
      ∑ k, c k * evaluate u (update z j (v k)) F := by
  change evalLower u F _ = ∑ k, c k * evalLower u F _
  rw [MultilinearMap.map_update_sum]
  exact sum_congr rfl fun k _ => MultilinearMap.map_update_smul _ _ _ _ _

variable [DecidableEq ι]

/-- The component array of a tensor. -/
def arrayOf (b : Basis ι ℝ V) (F : Tensor V r s) : Entries ι r s :=
  Matrix.of fun I J => components b r s F (I,J)

/-- The evaluation of a tensor as a matrix product. -/
theorem evaluate_matrix (b : Basis ι ℝ V) (u : Fin r → Dual ℝ V) (z : Fin s → V)
    (F : Tensor V r s) : evaluate u z F =
      (powerMatrix r (Matrix.of fun a k => u a (b k)) * arrayOf b F *
        powerMatrix s (Matrix.of fun k j => b.dualBasis k (z j))) id id := by
  conv_lhs => rw [expansion b F]
  simp only [map_sum,map_smul,evaluate_elementary,Matrix.mul_apply,sum_mul,smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => sum_congr rfl fun I _ => ?_
  simp only [powerMatrix,arrayOf,Matrix.of_apply,id,comp_apply]
  ring

end Evaluation

section Contraction

variable {ι : Type*} [Fintype ι] {r s : ℕ}

/-- The complete contraction of two arrays with a matrix in the upper slots and a matrix in the
lower slots. -/
def contraction (M N : Matrix ι ι ℝ) (U V : Entries ι r s) : ℝ :=
  (Uᵀ * (powerMatrix r M * V * powerMatrix s N)).trace

/-- The metric pairing of tensors is symmetric. -/
theorem metricPair_symm [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u) (F G : Tensor V r s) :
    metricPair L r s F G = metricPair L r s G F := by
  have hM : (Matrix.of fun i j => L (b i) (b j))ᵀ = Matrix.of fun i j => L (b i) (b j) :=
    Matrix.ext fun i j => hs _ _
  have hN (i j : ι) : (Matrix.of fun i j => L (b i) (b j))⁻¹ i j =
      (Matrix.of fun i j => L (b i) (b j))⁻¹ j i := by
    conv_lhs => rw [← hM,← Matrix.transpose_nonsing_inv]
    rfl
  rw [metricPair_components b L hs,metricPair_components b L hs,sum_comm]
  refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
  rw [prod_congr rfl fun i _ => show Matrix.of (fun i j => L (b i) (b j)) (J.1 i) (I.1 i) =
    Matrix.of (fun i j => L (b i) (b j)) (I.1 i) (J.1 i) from hs _ _,
    prod_congr rfl fun j _ => hN (J.2 j) (I.2 j)]
  ring

/-- The metric pairing of two tensors in a frame. -/
theorem metricPair_contraction [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u) (F G : Tensor V r s) :
    metricPair L r s F G = contraction (Matrix.of fun i j => L (b i) (b j))
      (Matrix.of fun i j => L (b i) (b j))⁻¹ (arrayOf b F) (arrayOf b G) := by
  set M : Matrix ι ι ℝ := Matrix.of fun i j => L (b i) (b j)
  have hM : Mᵀ = M := Matrix.ext fun i j => hs _ _
  have hN (i j : ι) : M⁻¹ i j = M⁻¹ j i := by
    conv_lhs => rw [← hM,← Matrix.transpose_nonsing_inv]
    rfl
  rw [metricPair_components b L hs]
  simp only [contraction,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => sum_congr rfl fun I _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun L' _ => sum_congr rfl fun K _ => ?_
  have he : ∏ j, M⁻¹ (J j) (L' j) = powerMatrix s M⁻¹ L' J :=
    prod_congr rfl fun j _ => hN (J j) (L' j)
  change _ * _ * (powerMatrix r M I K * ∏ j, M⁻¹ (J j) (L' j)) = _
  rw [he]
  change components b r s F (I,J) * components b r s G (K,L') * _ =
    components b r s F (I,J) * (powerMatrix r M I K * components b r s G (K,L') * _)
  ring

end Contraction

section Powers

variable {r s : ℕ}

/-- Replace one factor of a tensor power of a matrix. -/
theorem powerDifferential_row {κ : Type*} (P P' : Matrix (Fin r) κ ℝ) (K : Fin r → κ) :
    powerDifferential r P P' id K = ∑ i, powerMatrix r (P.updateRow i (P' i)) id K := by
  rw [powerDifferential,Matrix.of_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [powerMatrix,Matrix.of_apply,← mul_prod_erase univ _ (mem_univ i),mul_comm]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun j hj => ?_)
  · rw [id,Matrix.updateRow_self]
  · rw [id,Matrix.updateRow_ne (mem_erase.mp hj).1]

/-- Replace one factor of a tensor power of a matrix, for the columns. -/
theorem powerDifferential_column {κ : Type*} (P P' : Matrix κ (Fin s) ℝ) (K : Fin s → κ) :
    powerDifferential s P P' K id = ∑ i, powerMatrix s (P.updateCol i fun k => P' k i) K id := by
  rw [powerDifferential,Matrix.of_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [powerMatrix,Matrix.of_apply,← mul_prod_erase univ _ (mem_univ i),mul_comm]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun j hj => ?_)
  · rw [id,Matrix.updateCol_self]
  · rw [id,Matrix.updateCol_ne (mem_erase.mp hj).1]

theorem powerDifferential_add {κ τ : Type*} (P C D : Matrix κ τ ℝ) :
    powerDifferential r P (C + D) = powerDifferential r P C + powerDifferential r P D := by
  ext I J
  simp only [powerDifferential,Matrix.of_apply,Matrix.add_apply,mul_add,sum_add_distrib]

theorem powerDifferential_smul {κ τ : Type*} (c : ℝ) (P C : Matrix κ τ ℝ) :
    powerDifferential r P (c • C) = c • powerDifferential r P C := by
  ext I J
  simp only [powerDifferential,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The covariant derivative of an array is linear in the connection matrix and the derivative. -/
theorem covar_linear {κ : Type*} [Fintype κ] [DecidableEq κ] (c : ℝ) (Γ Δ : Matrix κ κ ℝ)
    (W D E : Entries κ r s) : covar (c • Γ + Δ) W (c • D + E) = c • covar Γ W D + covar Δ W E := by
  simp only [covar,infinitesimal,powerDifferential_add,powerDifferential_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_sub]
  abel

/-- The derivative of a tensor power along a connection matrix on the right and on the left. -/
theorem powerDifferential_connection {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ]
    [DecidableEq τ] (P : Matrix κ τ ℝ) (A : Matrix κ κ ℝ) (C : Matrix τ τ ℝ) :
    powerDifferential r P (P * C - A * P) =
      powerMatrix r P * infinitesimal r C - infinitesimal r A * powerMatrix r P := by
  have ha := matrixJet_linear P (P * C - A * P)
  exact ((ha.power r).unique (ha.connection_power r) (.of_forall fun _ => rfl)).2

theorem row_product {κ τ : Type*} [Fintype κ] (P P' : Matrix (Fin r) κ ℝ)
    (A : Matrix (Fin r → κ) τ ℝ) (J : τ) : (powerDifferential r P P' * A) id J =
      ∑ i, (powerMatrix r (P.updateRow i (P' i)) * A) id J := by
  simp only [Matrix.mul_apply,powerDifferential_row,sum_mul]
  exact sum_comm

theorem column_product {κ τ : Type*} [Fintype κ] (P P' : Matrix κ (Fin s) ℝ)
    (A : Matrix τ (Fin s → κ) ℝ) (I : τ) : (A * powerDifferential s P P') I id =
      ∑ i, (A * powerMatrix s (P.updateCol i fun k => P' k i)) I id := by
  simp only [Matrix.mul_apply,powerDifferential_column,mul_sum]
  exact sum_comm

end Powers

section Derivative

variable {B : Type*} {x : B} {δ : Direction x} {ι : Type} [Fintype ι] [DecidableEq ι] {r s : ℕ}

/-- The derivative of the inverse of the matrix of a metric. -/
theorem Direction.Var.inverse_metric {G N : B → Matrix ι ι ℝ} {D Γ : Matrix ι ι ℝ}
    (hi : ∀ᶠ y in δ.near, G y * N y = 1) (hG : δ.Var G (Γᵀ * G x + G x * Γ))
    (hN : δ.Var N D) : δ.Var N (N x * -Γᵀ - Γ * N x) := by
  have h₀ : (Γᵀ * G x + G x * Γ) * N x + G x * D = 0 := by
    refine (hG.mul hN).unique (P := fun y => G y * N y) ?_
    have hc : δ.Var (fun _ => (1 : Matrix ι ι ℝ)) 0 := fun i j => δ.const _
    exact hc.congr hi
  have hc : N x * G x = 1 := mul_eq_one_comm.mp (δ.point hi)
  have h := congrArg (N x * ·) h₀
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_zero,← Matrix.mul_assoc,hc,
    Matrix.one_mul] at h
  rw [Matrix.mul_assoc (N x * Γᵀ),δ.point hi,Matrix.mul_one] at h
  have he : D = N x * -Γᵀ - Γ * N x := by
    rw [Matrix.mul_neg,← sub_eq_zero,← h]
    abel
  exact he ▸ hN

omit [DecidableEq ι] in
theorem Direction.Var.trace {P : B → Matrix ι ι ℝ} {D : Matrix ι ι ℝ} (h : δ.Var P D) :
    δ.has (fun y => (P y).trace) D.trace := Direction.sum fun i => h i i

omit [Fintype ι] [DecidableEq ι] in
theorem Direction.Var.transpose {κ : Type} {P : B → Matrix ι κ ℝ} {D : Matrix ι κ ℝ}
    (h : δ.Var P D) : δ.Var (fun y => (P y)ᵀ) Dᵀ := fun i j => h j i

/-- The derivative of a complete contraction. The connection matrices cancel. -/
theorem contraction_var {M N : B → Matrix ι ι ℝ} {Γ : Matrix ι ι ℝ} {U V : B → Entries ι r s}
    {D E : Entries ι r s} (hM : δ.Var M (Γᵀ * M x + M x * Γ))
    (hN : δ.Var N (N x * -Γᵀ - Γ * N x)) (hU : δ.Var U D) (hV : δ.Var V E) :
    δ.has (fun y => contraction (M y) (N y) (U y) (V y))
      (contraction (M x) (N x) (covar Γ (U x) D) (V x) +
        contraction (M x) (N x) (U x) (covar Γ (V x) E)) := by
  have hM' : δ.Var M (M x * Γ - -Γᵀ * M x) := by
    rwa [Matrix.neg_mul,sub_neg_eq_add,add_comm]
  have h := (hU.transpose.mul (((hM'.connection_power r).mul hV).mul
    (hN.connection_power s))).trace
  refine (congrArg (δ.has fun y => contraction (M y) (N y) (U y) (V y)) ?_).mp h
  simp only [contraction,covar,infinitesimal_neg,← infinitesimal_transpose,Matrix.transpose_add,
    Matrix.transpose_sub,Matrix.transpose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.trace_add,Matrix.trace_sub,
    Matrix.trace_neg,sub_neg_eq_add,Matrix.mul_assoc]
  have hc : ((infinitesimal s Γ)ᵀ * ((U x)ᵀ * (powerMatrix r (M x) *
      (V x * powerMatrix s (N x))))).trace = ((U x)ᵀ * (powerMatrix r (M x) *
        (V x * (powerMatrix s (N x) * (infinitesimal s Γ)ᵀ)))).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  linarith

end Derivative

end Curvature.Optical.AngularGeometry
