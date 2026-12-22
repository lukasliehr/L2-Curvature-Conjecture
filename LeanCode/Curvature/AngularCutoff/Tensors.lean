import Curvature.AngularCutoff.Metric.Regularized

/-!
# Tensor contractions and regularized norm

Lemma `st:fm139-1:tensors`. In orthonormal bases a tensor is an array with the
square-sum norm, also for the Hermitian extension to complex slots. A pairing
of matching slots is a finite sum of products. The contraction of the tensor
square is the inner product with `∑ eᵢ ⊗ eᵢ`, whose length is the square root
of the dimension. The regularized length is the one of the previous lemma.
-/

open Filter Module Set Manifold InnerProductSpace
open scoped ContDiff Manifold Topology TensorProduct
noncomputable section

namespace Curvature.AngularCutoff.Tensors

section Arrays
variable {𝕜 ι α β : Type*} [RCLike 𝕜] [Fintype ι] [Fintype α] [Fintype β]

/-- The tensor product of two arrays. -/
def outer (F : EuclideanSpace 𝕜 α) (G : EuclideanSpace 𝕜 β) : EuclideanSpace 𝕜 (α × β) :=
  WithLp.toLp 2 fun q => F q.1 * G q.2

theorem outer_norm (F : EuclideanSpace 𝕜 α) (G : EuclideanSpace 𝕜 β) :
    ‖outer F G‖ = ‖F‖ * ‖G‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  simp only [outer, norm_mul, mul_pow]

/-- The bilinear pairing of the matching slots `ι`, with the other slots free. -/
def pair (F : EuclideanSpace 𝕜 (ι × α)) (G : EuclideanSpace 𝕜 (ι × β)) :
    EuclideanSpace 𝕜 (α × β) :=
  WithLp.toLp 2 fun q => ∑ i, F (i, q.1) * G (i, q.2)

theorem pair_norm (F : EuclideanSpace 𝕜 (ι × α)) (G : EuclideanSpace 𝕜 (ι × β)) :
    ‖pair F G‖ ≤ ‖F‖ * ‖G‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type_right (f := fun q => ‖F q‖ ^ 2),
    Fintype.sum_prod_type_right (f := fun q => ‖G q‖ ^ 2), Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have h : ‖∑ i, F (i, a) * G (i, b)‖ ≤ ∑ i, ‖F (i, a)‖ * ‖G (i, b)‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The scalar pairing of two arrays with the same slots. -/
theorem scalar_pair (F G : EuclideanSpace 𝕜 ι) : ‖∑ i, F i * G i‖ ≤ ‖F‖ * ‖G‖ := by
  have h : ‖∑ i, F i * G i‖ ≤ ∑ i, ‖F i‖ * ‖G i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact h.trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)

variable [DecidableEq ι]

/-- The array `δᵢⱼ`. -/
def unit (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq ι] : EuclideanSpace 𝕜 (ι × ι) :=
  WithLp.toLp 2 fun q => if q.1 = q.2 then 1 else 0

/-- The linear contraction `H ↦ ∑ Hᵢᵢ` on the tensor square. -/
def contraction (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] [DecidableEq ι] :
    EuclideanSpace 𝕜 (ι × ι) →L[𝕜] 𝕜 :=
  toDual 𝕜 _ (unit 𝕜 ι)

theorem contraction_apply (H : EuclideanSpace 𝕜 (ι × ι)) :
    contraction 𝕜 ι H = ∑ i, H (i, i) := by
  rw [contraction, toDual_apply_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  simp [unit]

theorem contraction_outer (F G : EuclideanSpace 𝕜 ι) :
    contraction 𝕜 ι (outer F G) = ∑ i, F i * G i := contraction_apply _

theorem contraction_norm : ‖contraction 𝕜 ι‖ = √(Fintype.card ι) := by
  rw [contraction, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  simp [unit, apply_ite norm, ite_pow]

/-- The contraction on the tensor square of the covariant two-tensors in
dimension three, also with complex components. -/
theorem contraction_three : ‖contraction 𝕜 (Fin 3 × Fin 3)‖ = 3 := by
  rw [contraction_norm, Fintype.card_prod, Fintype.card_fin,
    show ((3 * 3 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Arrays

section Intrinsic
open Metric.Compatible (trace traceRest)
variable {X A B : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- The pairing of the matching factor `X` in two tensors, without a basis. -/
def pairing (F : X ⊗[ℝ] A) (G : X ⊗[ℝ] B) : A ⊗[ℝ] B :=
  traceRest X (A ⊗[ℝ] B) (TensorProduct.tensorTensorTensorComm ℝ X A X B (F ⊗ₜ[ℝ] G))

theorem pairing_tmul (x y : X) (a : A) (b : B) :
    pairing (x ⊗ₜ[ℝ] a) (y ⊗ₜ[ℝ] b) = inner ℝ x y • (a ⊗ₜ[ℝ] b) := rfl

/-- Coefficients in the second factor for an orthonormal basis of the first. -/
theorem expand {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ X) (T : X ⊗[ℝ] A) :
    ∃ c : ι → A, T = ∑ i, e i ⊗ₜ[ℝ] c i ∧ ‖T‖ = √(∑ i, ‖c i‖ ^ 2) := by
  classical
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left e.toBasis T
  rw [Finsupp.sum_fintype _ _ (fun i => TensorProduct.tmul_zero _ _)] at hc
  simp only [e.coe_toBasis] at hc
  refine ⟨c, hc.symm, (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg _ ?_)⟩
  rw [← real_inner_self_eq_norm_sq, ← hc, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_sum, TensorProduct.inner_tmul, e.inner_eq_ite]
  simp

theorem pairing_norm [FiniteDimensional ℝ X] (F : X ⊗[ℝ] A) (G : X ⊗[ℝ] B) :
    ‖pairing F G‖ ≤ ‖F‖ * ‖G‖ := by
  let e := stdOrthonormalBasis ℝ X
  obtain ⟨f, hf, hf'⟩ := expand e F
  obtain ⟨g, hg, hg'⟩ := expand e G
  have he : pairing (∑ i, e i ⊗ₜ[ℝ] f i) (∑ i, e i ⊗ₜ[ℝ] g i) = ∑ i, f i ⊗ₜ[ℝ] g i := by
    simp only [pairing, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ j, inner ℝ (e j) (e i) • (f j ⊗ₜ[ℝ] g i) = _
    simp [e.inner_eq_ite]
  rw [hf', hg', hf, hg, he]
  refine (norm_sum_le _ _).trans ?_
  simp only [TensorProduct.norm_tmul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The norm of the metric contraction of a tensor square. -/
theorem trace_norm (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] :
    ‖LinearMap.toContinuousLinearMap (trace X)‖ = √(finrank ℝ X) := by
  let e := stdOrthonormalBasis ℝ X
  let w : X ⊗[ℝ] X := ∑ i, e i ⊗ₜ[ℝ] e i
  have hw : LinearMap.toContinuousLinearMap (trace X) = toDual ℝ (X ⊗[ℝ] X) w := by
    refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x y => ?_)
    change inner ℝ x y = inner ℝ w (x ⊗ₜ[ℝ] y)
    simp only [w, sum_inner, TensorProduct.inner_tmul]
    rw [← e.sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [hw, LinearIsometryEquiv.norm_map]
  refine (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg _ ?_)
  rw [← real_inner_self_eq_norm_sq]
  simp only [w, sum_inner, inner_sum, TensorProduct.inner_tmul, e.inner_eq_ite]
  simp

/-- For a three-dimensional cotangent space `S` the contraction on the tensor
square of `S ⊗ S` has norm `3`. -/
theorem trace_three {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] (h : finrank ℝ S = 3) :
    ‖LinearMap.toContinuousLinearMap (trace (S ⊗[ℝ] S))‖ = 3 := by
  rw [trace_norm, finrank_tensorProduct, h, show ((3 * 3 : ℕ) : ℝ) = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

end Intrinsic

section Regularized
open Metric (Compatible length)
variable {𝕜 E H M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace 𝕜 (V x)]

/-- The length `R_ε(F)` and its derivative along a metric connection. -/
theorem regularized (C : Compatible 𝕜 I V) {F : ∀ x, V x} (hF : ∀ p, C.Smooth F p) {ε : ℝ}
    (hε : 0 < ε) :
    (∀ x, √(‖(0 : V x)‖ ^ 2 + ε ^ 2) - ε = 0 ∧
      LipschitzWith 1 (fun G : V x => √(‖G‖ ^ 2 + ε ^ 2) - ε)) ∧
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (length F ε) ∧
    ∀ (p : M) (Z : TangentSpace I p), mvfderiv I (length F ε) p Z =
        RCLike.re (inner 𝕜 (F p) (C.D F p Z)) / √(‖F p‖ ^ 2 + ε ^ 2) ∧
      |mvfderiv I (length F ε) p Z| ≤ ‖C.D F p Z‖ := by
  obtain ⟨hs, -, hd, -⟩ := Metric.regularized.{_, _, _, _, _, 0} C hF hε
  exact ⟨fun x => Metric.fibre hε, hs, fun p Z =>
    ⟨(hd p Z).1.trans (by rw [inner_re_symm]), (hd p Z).2⟩⟩

end Regularized
end Curvature.AngularCutoff.Tensors
