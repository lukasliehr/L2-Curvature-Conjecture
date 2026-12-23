import Curvature.Coulomb.Restart.Action

/-!
# The intrinsic bound of the action

For Lemma `st:coulomb-restart:remainder`. On a leaf with (S) the covariant derivative of `β(φ,F)`
is `β(dφ,F) + β(φ,∇F)`. The first term is bounded by Hölder's inequality `2 = 3, 6`, the second
one by the supremum bound. The estimate extends from test functions to `X` by density.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)
open Einstein.Iteration (productL2 productL2_ae)
open Sobolev (axis classicalGradient)
open Sobolev.Homogeneous (Test)

local notation "I" => 𝓘(ℝ, X)

variable {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₃] [InnerProductSpace ℝ V₃]
  [FiniteDimensional ℝ V₃]

section Fields

omit [FiniteDimensional ℝ V₂] [FiniteDimensional ℝ V₃]

theorem fieldOne_map (T : V₂ →L[ℝ] V₃) {F : X → Form V₂} {G : X → Form V₃} {x : X}
    (h : ∀ j, G x j = T (F x j)) : fieldOne G x = mapValues T (fieldOne F) x := by
  refine MultilinearMap.ext fun w => ?_
  rw [mapValues_apply]
  refine (fieldOne_apply G x w).trans (Eq.trans ?_ (congrArg T (fieldOne_apply F x w)).symm)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h, map_smul]

theorem fieldTwo_map (T : V₂ →L[ℝ] V₃) {F : X → Form (Form V₂)} {G : X → Form (Form V₃)} {x : X}
    (h : ∀ i j, G x i j = T (F x i j)) : fieldTwo G x = mapValues T (fieldTwo F) x := by
  refine MultilinearMap.ext fun w => ?_
  rw [mapValues_apply]
  refine (fieldTwo_apply G x w).trans (Eq.trans ?_ (congrArg T (fieldTwo_apply F x w)).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h, map_smul]

/-- The size of a field under pointwise linear maps of its values. -/
theorem CoordinateLeaf.size_map_le (S : CoordinateLeaf) {i : ℕ} {U : Field X V₂ i}
    {W : Field X V₃ i} {m : ℝ} (hm : 0 ≤ m) (hU : Mem S.riem 2 U) (T : X → V₂ →L[ℝ] V₃)
    (hT : ∀ x, ‖T x‖ ≤ m) (h : ∀ᵐ x, W x = mapValues (T x) U x) :
    size S.riem 2 W ≤ m * size S.riem 2 U := by
  have h₁ : eLpNorm (length S.riem W) 2 (volumeMeasure S.riem) ≤
      ENNReal.ofReal m * eLpNorm (length S.riem U) 2 (volumeMeasure S.riem) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
    filter_upwards [(ae_density S.riem).mpr h] with x hx
    rw [Real.norm_of_nonneg (length_nonneg S.riem _ x),
      Real.norm_of_nonneg (length_nonneg S.riem _ x), length_congr S.riem hx]
    exact (length_mapValues_le S.riem (T x) U x).trans
      (mul_le_mul_of_nonneg_right (hT x) (length_nonneg S.riem _ x))
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.finite.ne) h₁
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm] at h₂

end Fields

omit [FiniteDimensional ℝ V₁] in
/-- The covariant derivative of a product. -/
theorem CoordinateLeaf.covL_product (S : CoordinateLeaf) {β : V₁ →L[ℝ] V₂ →L[ℝ] V₃} {z : X → V₁}
    {Q : X → Form V₁} {F : H1 ℝ (Form V₂)} {G : H1 ℝ (Form V₃)}
    (h₁ : ∀ᵐ x, G.value x = formAct β (z x) (F.value x))
    (h₂ : ∀ᵐ x, ∀ i j, G.gradient x i j =
      β (Q x i) (F.value x j) + β (z x) (F.gradient x i j)) :
    ∀ᵐ x, ∀ i j, S.covL V₃ G x i j =
      β (Q x i) (F.value x j) + β (z x) (S.covL V₂ F x i j) := by
  filter_upwards [h₁, h₂, S.covL_ae F, S.covL_ae G] with x a₁ a₂ a₃ a₄ i j
  rw [a₃, a₄]
  change G.gradient x i j - S.connection V₃ x (G.value x) i j =
    _ + β (z x) (F.gradient x i j - S.connection V₂ x (F.value x) i j)
  rw [a₂, a₁, CoordinateLeaf.connection_apply, CoordinateLeaf.connection_apply, map_sub, map_sum,
    add_sub_assoc]
  simp only [map_smul, formAct_apply]

theorem size_arith {g₁ g₂ f₁ f₂ d₁ d₂ a b c s C p : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ 1 + C) (hp : 0 ≤ p)
    (hb : 0 ≤ b) (h₁ : g₁ ≤ c * (s * p) * f₁) (h₂ : g₂ ≤ d₁ + d₂) (h₃ : d₁ ≤ c * (a * b))
    (h₄ : a ≤ (1 + C) * p) (h₅ : b ≤ (1 + C) * (f₁ + f₂)) (h₆ : d₂ ≤ c * (s * p) * f₂) :
    g₁ + g₂ ≤ c * (s + (1 + C) ^ 2) * p * (f₁ + f₂) := by
  have h₇ : a * b ≤ (1 + C) * p * ((1 + C) * (f₁ + f₂)) :=
    mul_le_mul h₄ h₅ hb (mul_nonneg hC hp)
  have h₈ := mul_le_mul_of_nonneg_left h₇ hc
  calc g₁ + g₂ ≤ c * (s * p) * f₁ + (c * ((1 + C) * p * ((1 + C) * (f₁ + f₂))) +
        c * (s * p) * f₂) := by linarith
    _ = _ := by ring

namespace RegularLeaf

variable {C_S K : ℝ} (S : RegularLeaf C_S K) {β : V₁ →L[ℝ] V₂ →L[ℝ] V₃} {c : ℝ}

/-- The third norm of the gradient. -/
theorem gradient_three (v : Elliptic.X ℝ V₁) : Mem S.riem 3 (fieldOne v.gradient) ∧
    size S.riem 3 (fieldOne v.gradient) ≤ (1 + C_S) * (S.normX V₁).size v := by
  letI := FiniteDimensional.complete ℝ V₁
  obtain ⟨h₁, h₂⟩ := IsX.gradient_bound S.sobolev (S.isX v) (p := 3) ⟨by norm_num, by norm_num⟩
  rw [S.normX_eq (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)] at h₂
  exact ⟨h₁, h₂⟩

omit [FiniteDimensional ℝ V₁] in
/-- The size of a derivative of the form `β(Q,F) + β(φ,A)`. -/
theorem derivative_size (hc : 0 ≤ c) (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖) {m : ℝ} (hm : 0 ≤ m)
    {φ : X → V₁} (hφ : ∀ x, ‖φ x‖ ≤ m) (Φ : X →ᵇ V₁) (hΦ : ∀ x, Φ x = φ x) {Q : X → Form V₁}
    (hQ : Mem S.riem 3 (fieldOne Q)) {F₀ : X → Form V₂} (hF : Mem S.riem 6 (fieldOne F₀))
    (A : L2Field (Form (Form V₂))) (B : L2Field (Form (Form V₃)))
    (h : ∀ᵐ x, ∀ i j, B x i j = β (Q x i) (F₀ x j) + β (φ x) (A x i j)) :
    size S.riem 2 (fieldTwo B) ≤
      c * (size S.riem 3 (fieldOne Q) * size S.riem 6 (fieldOne F₀)) +
        c * m * size S.riem 2 (fieldTwo A) := by
  obtain ⟨D₂, h₂⟩ : ∃ D₂ : L2Field (Form (Form V₃)), ∀ᵐ x, ∀ i j, D₂ x i j = β (φ x) (A x i j) := by
    refine ⟨productL2 (formAct (formAct β)) Φ A, ?_⟩
    filter_upwards [productL2_ae (formAct (formAct β)) Φ A] with x hx i j
    rw [hx, hΦ, formAct_apply, formAct_apply]
  have h₁ : ∀ᵐ x, ∀ i j, (B - D₂) x i j = β (Q x i) (F₀ x j) := by
    filter_upwards [h₂, Lp.coeFn_sub B D₂, h] with x a₁ a₂ a₃ i j
    rw [a₂]
    change B x i j - D₂ x i j = _
    rw [a₁, a₃, add_sub_cancel_right]
  have b₁ := size_product S.riem β hc hβ hQ hF h₁
  have b₂ : size S.riem 2 (fieldTwo D₂) ≤ c * m * size S.riem 2 (fieldTwo A) := by
    refine S.size_map_le (mul_nonneg hc hm) (S.two_mem _) (fun x => β (φ x)) (fun x => ?_)
      (h₂.mono fun x hx => fieldTwo_map _ hx)
    exact (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg _)) (hβ _)).trans
      (mul_le_mul_of_nonneg_left (hφ x) hc)
  have b₃ := (S.normTwo V₃).add_le (B - D₂) D₂
  rw [sub_add_cancel] at b₃
  exact b₃.trans (add_le_add b₁ b₂)

omit [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₃] in
/-- The size of a value of the form `β(φ,F)`. -/
theorem value_size (hc : 0 ≤ c) (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖) {m : ℝ} (hm : 0 ≤ m)
    {φ : X → V₁} (hφ : ∀ x, ‖φ x‖ ≤ m) (A : L2Field (Form V₂)) (B : L2Field (Form V₃))
    (h : ∀ᵐ x, B x = formAct β (φ x) (A x)) :
    size S.riem 2 (fieldOne B) ≤ c * m * size S.riem 2 (fieldOne A) := by
  refine S.size_map_le (mul_nonneg hc hm) (S.one_mem _) (fun x => β (φ x)) (fun x => ?_)
    (h.mono fun x hx => fieldOne_map _ fun j => ?_)
  · exact (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg _)) (hβ _)).trans
      (mul_le_mul_of_nonneg_left (hφ x) hc)
  · rw [hx, formAct_apply]

/-- The supremum of a test function on the leaf. -/
theorem test_sup_le (φ : Test V₁) (x : X) :
    ‖φ x‖ ≤ supConstant C_S * (S.normX V₁).size (Elliptic.X.test ℝ φ) := by
  have h := S.sup_bound (Elliptic.X.test ℝ φ) x
  rwa [Elliptic.X.representative_test] at h

/-- The derivative of the product with a test function in terms of the class. -/
theorem test_derivative (φ : Test V₁) (F : H1 ℝ (Form V₂)) {q : X → Form V₁}
    (hq : ∀ᵐ x, q x = classicalGradient φ x) :
    ∀ᵐ x, ∀ i j, S.covL V₃ (action β (Elliptic.X.test ℝ φ) F) x i j =
      β (q x i) (F.value x j) + β (φ x) (S.covL V₂ F x i j) := by
  filter_upwards [S.covL_product (action_test β φ F).1 (action_test β φ F).2, hq] with x h₁ h₂ i j
  rw [h₁, h₂]

/-- The estimate for given values and derivatives. -/
theorem product_size (hc : 0 ≤ c) (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖) {φ : Test V₁}
    {v : Elliptic.X ℝ V₁} (hv : Elliptic.X.test ℝ φ = v) (F : H1 ℝ (Form V₂))
    (G : H1 ℝ (Form V₃)) (h₁ : ∀ᵐ x, G.value x = formAct β (φ x) (F.value x))
    (h₂ : ∀ᵐ x, ∀ i j, S.covL V₃ G x i j =
      β (v.gradient x i) (F.value x j) + β (φ x) (S.covL V₂ F x i j)) :
    (S.normH V₃).size G ≤ c * (supConstant C_S + (1 + C_S) ^ 2) * (S.normX V₁).size v *
      (S.normH V₂).size F := by
  have p₀ := (S.normX V₁).nonneg v
  have hm := mul_nonneg (supConstant_nonneg S.sobolev.1) p₀
  have h₀ (x : X) : ‖φ x‖ ≤ supConstant C_S * (S.normX V₁).size v := hv ▸ S.test_sup_le φ x
  have h₃ := S.gradient_three v
  have h₆ := S.interpolate_six F
  have hΦ (x : X) : boundedL V₁ v x = φ x := by
    rw [boundedL_apply, ← hv, Elliptic.X.representative_test]
  have a₁ := S.value_size hc hβ hm h₀ F.value G.value h₁
  have a₂ := S.derivative_size hc hβ hm h₀ (boundedL V₁ v) hΦ h₃.1 h₆.1 (S.covL V₂ F)
    (S.covL V₃ G) h₂
  have e₁ := S.normH_size F
  have e₂ := S.normH_size G
  have a₃ := h₆.2
  rw [e₁] at a₃
  rw [e₁, e₂]
  exact size_arith hc (add_nonneg zero_le_one S.sobolev.1) p₀ ENNReal.toReal_nonneg a₁ a₂ le_rfl
    h₃.2 a₃ le_rfl

theorem test_action_size (hc : 0 ≤ c) (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖) (φ : Test V₁)
    (F : H1 ℝ (Form V₂)) : (S.normH V₃).size (action β (Elliptic.X.test ℝ φ) F) ≤
      c * (supConstant C_S + (1 + C_S) ^ 2) * (S.normX V₁).size (Elliptic.X.test ℝ φ) *
        (S.normH V₂).size F :=
  S.product_size hc hβ rfl F _ (action_test β φ F).1
    (S.test_derivative φ F (Elliptic.X.ofTest_gradient ℝ φ))

/-- The intrinsic bound of the action. -/
theorem action_size (hc : 0 ≤ c) (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖) (v : Elliptic.X ℝ V₁)
    (F : H1 ℝ (Form V₂)) : (S.normH V₃).size (action β v F) ≤
      c * (supConstant C_S + (1 + C_S) ^ 2) * (S.normX V₁).size v * (S.normH V₂).size F := by
  have h₁ : Continuous fun v : Elliptic.X ℝ V₁ => (S.normH V₃).size (action β v F) :=
    (S.normH V₃).continuous.comp ((action β).continuous.clm_apply continuous_const)
  have h₂ : Continuous fun v : Elliptic.X ℝ V₁ => c * (supConstant C_S + (1 + C_S) ^ 2) *
      (S.normX V₁).size v * (S.normH V₂).size F :=
    (continuous_const.mul (S.normX V₁).continuous).mul continuous_const
  exact Elliptic.X.test_dense.induction_on v (isClosed_le h₁ h₂) fun φ =>
    S.test_action_size hc hβ φ F

end RegularLeaf
end Curvature.Coulomb
