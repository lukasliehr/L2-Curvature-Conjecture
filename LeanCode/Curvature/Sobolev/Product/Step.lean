import Curvature.Sobolev.Product.Norm

/-!
# One product rule on the three-letter array

Use the identity letter and the two derivatives. In the estimate
the first term carries the undifferentiated first factor. The
identity letter never contributes to the second product term.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Sobolev.Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def dot (u v : 𝓢(X,E)) : 𝓢(X,ℝ) := SchwartzMap.pairing (innerSL ℝ) u v

omit [FiniteDimensional ℝ E] in
theorem dot_apply (u v : 𝓢(X,E)) (x : X) : dot u v x = ⟪u x,v x⟫_ℝ := rfl

omit [FiniteDimensional ℝ E] in
theorem dot_comm (u v : 𝓢(X,E)) : dot u v = dot v u := by
  ext x : 1
  exact real_inner_comm _ _

omit [FiniteDimensional ℝ E] in
theorem dot_sub_left (u w v : 𝓢(X,E)) : dot (u-w) v = dot u v - dot w v := by
  ext x : 1
  exact inner_sub_left _ _ _

omit [FiniteDimensional ℝ E] in
theorem dot_sub_right (u v w : 𝓢(X,E)) : dot u (v-w) = dot u v - dot u w := by
  ext x : 1
  exact inner_sub_right _ _ _

omit [FiniteDimensional ℝ E] in
theorem jet_dot (u v : 𝓢(X,E)) (i : Fin 2) :
    jet (dot u v) (some i) = dot u (jet v (some i)) + dot (jet u (some i)) v := by
  ext x : 1
  change (∂_{axis i} (dot u v)) x =
    ⟪u x,(∂_{axis i} v) x⟫_ℝ + ⟪(∂_{axis i} u) x,v x⟫_ℝ
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hh := DFunLike.congr_fun
    ((u.differentiableAt (x := x)).hasFDerivAt.inner ℝ (v.differentiableAt (x := x)).hasFDerivAt).fderiv (axis i)
  exact hh

omit [FiniteDimensional ℝ E] in
theorem size_product (k : ℕ) (u v : 𝓢(X,E)) (i : Option (Fin 2)) :
    size k (jet (dot u v) i) ≤ size k (dot u (jet v i)) + size k (dot (jet u i) v) := by
  cases i with
  | none => exact le_add_of_nonneg_right (size_nonneg _ _)
  | some i =>
    rw [jet_dot,size,map_add]
    exact norm_add_le _ _

theorem rows_mono {a b : Rows} (h : ∀ i, 0 ≤ a i ∧ a i ≤ b i) : ‖a‖ ≤ ‖b‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (h i).1 (h i).2 _

theorem step {k m n l : ℕ} (u v : 𝓢(X,E)) {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C)
    (h₁ : ∀ w, size k (dot u w) ≤ A * size m w + B * size n w)
    (h₂ : ∀ w, size k (dot w v) ≤ C * size l w) :
    size (k+1) (dot u v) ≤ A * size (m+1) v + B * size (n+1) v + C * size (l+1) u := by
  have he : ‖row k (dot u v)‖ ≤ ‖A • row m v + B • row n v + C • row l u‖ := by
    refine rows_mono fun i => ⟨size_nonneg _ _,?_⟩
    exact (size_product k u v i).trans (add_le_add (h₁ (jet v i)) (h₂ (jet u i)))
  rw [← row_norm]
  refine he.trans ((norm_add_le ..).trans ((add_le_add_left (norm_add_le ..) _).trans_eq ?_))
  rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,
    Real.norm_of_nonneg hc,row_norm,row_norm,row_norm]

end Curvature.Sobolev.Product
