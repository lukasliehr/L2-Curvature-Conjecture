import Curvature.Coulomb.Restart.InverseOperator
import Curvature.Coulomb.Window.BilinearAction

/-!
# The bounded action of `X` on one-forms of class `H¹`

For Lemma `st:coulomb-restart:remainder`. For a bilinear map `β` of the values the operators
`F ↦ β(φ,F)`, `φ` a test function, extend to a bounded linear map of `X` into the operators on
`H¹`. The value of the extension is the pointwise product with the continuous representative. On a
leaf with (S) its intrinsic bound is `c (4C_S^{3/2} + (1+C_S)²)`.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)
open Connection.Buffer (Cb zero)
open Einstein.Iteration (productL2 productL2_ae)
open Sobolev (axis classicalGradient)
open Sobolev.Homogeneous (Test)
open Window (EquivalentNorm mulH value_mulH gradient_mulH)

local notation "I" => 𝓘(ℝ, X)

variable {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₃] [InnerProductSpace ℝ V₃]
  [FiniteDimensional ℝ V₃]

section Instances

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

instance normedX : NormedAddCommGroup (Elliptic.X ℝ V) := inferInstance

instance spaceX : NormedSpace ℝ (Elliptic.X ℝ V) := inferInstance

instance normedH : NormedAddCommGroup (H1 ℝ V) := inferInstance

instance spaceH : NormedSpace ℝ (H1 ℝ V) := inferInstance

instance monoidX : AddCommMonoid (Elliptic.X ℝ V) := inferInstance

instance moduleX : Module ℝ (Elliptic.X ℝ V) := inferInstance

instance monoidH : AddCommMonoid (H1 ℝ V) := inferInstance

instance moduleH : Module ℝ (H1 ℝ V) := inferInstance

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

instance operatorNorm : NormedAddCommGroup (H1 ℝ V →L[ℝ] H1 ℝ W) :=
  ContinuousLinearMap.toNormedAddCommGroup

instance operatorSpace : NormedSpace ℝ (H1 ℝ V →L[ℝ] H1 ℝ W) := ContinuousLinearMap.toNormedSpace

instance operatorMonoid : AddCommMonoid (H1 ℝ V →L[ℝ] H1 ℝ W) := inferInstance

instance operatorModule : Module ℝ (H1 ℝ V →L[ℝ] H1 ℝ W) := inferInstance

instance operatorTopology : TopologicalSpace (H1 ℝ V →L[ℝ] H1 ℝ W) := inferInstance

end Instances

section Pointwise

omit [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₃]

/-- The action of a bilinear map on the components of a one-form. -/
def formAct (β : V₁ →L[ℝ] V₂ →L[ℝ] V₃) : V₁ →L[ℝ] Form V₂ →L[ℝ] Form V₃ :=
  (formMapL V₂ V₃).comp β

theorem formAct_apply (β : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (z : V₁) (F : Form V₂) (j : Fin 3) :
    formAct β z F j = β z (F j) := formMap_apply (β z) F j

theorem formAct_le {β : V₁ →L[ℝ] V₂ →L[ℝ] V₃} {c : ℝ} (hc : 0 ≤ c)
    (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖) (z : V₁) (F : Form V₂) :
    ‖formAct β z F‖ ≤ c * ‖z‖ * ‖F‖ := by
  have h : ‖β z‖ ≤ c * ‖z‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg _)) (hβ z)
  exact ((formMap (β z)).le_opNorm F).trans
    (mul_le_mul_of_nonneg_right ((formMap_norm_le _).trans h) (norm_nonneg _))

omit [FiniteDimensional ℝ V₂] in
/-- The norm of the product of two one-forms. -/
theorem product_norm_le {β : V₁ →L[ℝ] V₂ →L[ℝ] V₃} {c : ℝ} (hc : 0 ≤ c)
    (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖) (G : Form V₁) (F : Form V₂) {D : Form (Form V₃)}
    (hD : ∀ i j, D i j = β (G i) (F j)) : ‖D‖ ≤ c * (‖G‖ * ‖F‖) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  rw [Elliptic.hessian_sq, mul_pow, mul_pow, Elliptic.form_sq, Elliptic.form_sq,
    Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [hD, ← mul_pow, ← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) (hβ _ _) 2

end Pointwise

/-- The product of a test function with a one-form of class `H¹`. -/
theorem test_action (β : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (φ : Test V₁) :
    ∃ T : H1 ℝ (Form V₂) →L[ℝ] H1 ℝ (Form V₃), ∀ F : H1 ℝ (Form V₂),
      (∀ᵐ x, (T F).value x = formAct β (φ x) (F.value x)) ∧
      ∀ᵐ x, ∀ i j, (T F).gradient x i j =
        β (classicalGradient φ x i) (F.value x j) + β (φ x) (F.gradient x i j) := by
  obtain ⟨u, hu⟩ := test_class 1 φ
  refine ⟨mulH (formAct β) u, fun F => ⟨?_, ?_⟩⟩
  · filter_upwards [value_mulH (formAct β) u F] with x hx
    rw [hx, hu]
  · filter_upwards [gradient_mulH (formAct β) u F (hu ▸ φ.contDiff)] with x hx i j
    rw [hx, hu]
    rfl

/-- The constant of the coordinate estimate. -/
def actionConstant : ℝ := Elliptic.C_X + (1 + Elliptic.S) * Elliptic.S

theorem sobolev_nonneg : 0 ≤ Elliptic.S := Sobolev.S₃_pos.le

theorem actionConstant_nonneg : 0 ≤ actionConstant :=
  add_nonneg Elliptic.C_X_pos.le
    (mul_nonneg (add_nonneg zero_le_one sobolev_nonneg) sobolev_nonneg)

/-- The third norm of the gradient. -/
theorem gradient_three (u : Elliptic.X ℝ V₁) : MemLp (⇑u.gradient) 3 ∧
    (eLpNorm (⇑u.gradient) 3 volume).toReal ≤ (1 + Elliptic.S) * ‖u‖ := by
  have h₂ := Lp.memLp u.gradient
  have h₆ := u.gradient_l6
  obtain ⟨hm, hb⟩ := FiniteBochner.six_interpolation (p := 3) (θ := 1/2) (by norm_num)
    (by norm_num) h₂ h₆.1
  rw [ENNReal.ofReal_ofNat] at hm hb
  refine ⟨hm, hb.trans ?_⟩
  have h₃ : (eLpNorm (⇑u.gradient) 6 volume).toReal ≤ Elliptic.S * ‖u.hessian‖ := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) h₆.2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal sobolev_nonneg, toReal_enorm] at h
  have hr := root_mul_le (a := (eLpNorm (⇑u.gradient) 2 volume).toReal)
    (b := (eLpNorm (⇑u.gradient) 6 volume).toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
  refine hr.trans ?_
  rw [Elliptic.X.norm_eq, ← Lp.norm_def]
  have hn := mul_nonneg sobolev_nonneg (norm_nonneg u.gradient)
  have hn' := norm_nonneg u.hessian
  nlinarith

/-- The second norm of a product of classes of order three and six and of a multiple. -/
theorem product_two {M : Type*} [MeasurableSpace M] {μ : Measure M} {E₁ E₂ E₃ E₄ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    [NormedAddCommGroup E₄] {q : M → E₁} {f : M → E₂} {k : M → E₃} {G : M → E₄} {c m : ℝ}
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hq : MemLp q 3 μ) (hf : MemLp f 6 μ) (hk : MemLp k 2 μ)
    (hb : ∀ᵐ x ∂μ, ‖G x‖ ≤ c * (‖q x‖ * ‖f x‖) + m * ‖k x‖) :
    (eLpNorm G 2 μ).toReal ≤ c * ((eLpNorm q 3 μ).toReal * (eLpNorm f 6 μ).toReal) +
      m * (eLpNorm k 2 μ).toReal := by
  have h₁ : eLpNorm (fun x => c * (‖q x‖ * ‖f x‖)) 2 μ ≤
      ENNReal.ofReal c * (eLpNorm q 3 μ * eLpNorm f 6 μ) := by
    have h := eLpNorm_const_smul c (fun x => ‖q x‖ * ‖f x‖) 2 μ
    rw [Real.enorm_of_nonneg hc] at h
    refine h.trans_le (mul_le_mul_right ((holder_three_six hq.1.norm hf.1.norm).trans_eq ?_) _)
    rw [eLpNorm_norm, eLpNorm_norm]
  have h₂ : eLpNorm (fun x => m * ‖k x‖) 2 μ ≤ ENNReal.ofReal m * eLpNorm k 2 μ := by
    have h := eLpNorm_const_smul m (fun x => ‖k x‖) 2 μ
    rw [Real.enorm_of_nonneg hm, eLpNorm_norm] at h
    exact h.le
  have h₃ : eLpNorm G 2 μ ≤ ENNReal.ofReal c * (eLpNorm q 3 μ * eLpNorm f 6 μ) +
      ENNReal.ofReal m * eLpNorm k 2 μ := by
    refine (eLpNorm_mono_ae (g := fun x => c * (‖q x‖ * ‖f x‖) + m * ‖k x‖) ?_).trans
      ((eLpNorm_add_le ((hq.1.norm.mul hf.1.norm).const_mul c) (hk.1.norm.const_mul m)
        one_le_two).trans (add_le_add h₁ h₂))
    filter_upwards [hb] with x hx
    exact hx.trans (le_abs_self _)
  have n₁ : ENNReal.ofReal c * (eLpNorm q 3 μ * eLpNorm f 6 μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hq.2.ne hf.2.ne)
  have n₂ : ENNReal.ofReal m * eLpNorm k 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.2.ne
  have h₄ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨n₁, n₂⟩) h₃
  rwa [ENNReal.toReal_add n₁ n₂, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hm] at h₄

theorem action_arith {a b v g T U c p K σ : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hσ : 0 ≤ σ) (hv : 0 ≤ v)
    (hU : 0 ≤ U) (h₁ : a ≤ c * (K * p) * v) (h₂ : b ≤ c * (T * U) + c * (K * p) * g)
    (hT : T ≤ (1 + σ) * p) (hU' : U ≤ σ * g) :
    a + b ≤ c * (K + (1 + σ) * σ) * p * (v + g) := by
  have h₃ : T * U ≤ (1 + σ) * p * (σ * g) := mul_le_mul hT hU' hU (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₃ hc
  have h₅ : 0 ≤ c * ((1 + σ) * p * (σ * v)) := by positivity
  calc a + b ≤ c * (K * p) * v + (c * ((1 + σ) * p * (σ * g)) + c * (K * p) * g) +
        c * ((1 + σ) * p * (σ * v)) := by linarith
    _ = _ := by ring

omit [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₃] in
/-- The gradient of the product with a test function, pointwise. -/
theorem test_gradient_le {β : V₁ →L[ℝ] V₂ →L[ℝ] V₃} {c m : ℝ} (hc : 0 ≤ c)
    (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖) {z : V₁} (hz : ‖z‖ ≤ m) (Q : Form V₁) (F : Form V₂)
    (D : Form (Form V₂)) {G : Form (Form V₃)} (h : ∀ i j, G i j = β (Q i) (F j) + β z (D i j)) :
    ‖G‖ ≤ c * (‖Q‖ * ‖F‖) + c * m * ‖D‖ := by
  have hd : G = (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => β (Q i) (F j)) +
      formAct (formAct β) z D := PiLp.ext fun i => PiLp.ext fun j => h i j
  rw [hd]
  refine (norm_add_le _ _).trans (add_le_add (product_norm_le hc hβ _ _ fun _ _ => rfl) ?_)
  exact (formAct_le hc (formAct_le hc hβ) _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz hc) (norm_nonneg _))

omit [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₃] in
/-- The coordinate estimate for classes. -/
theorem product_class_le {β : V₁ →L[ℝ] V₂ →L[ℝ] V₃} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖) {φ : X → V₁} (hφ : ∀ x, ‖φ x‖ ≤ m)
    {q Q : X → Form V₁} (hq : ∀ᵐ x, q x = Q x) (m₃ : MemLp q 3 volume)
    (F₀ : L2Field (Form V₂)) (m₆ : MemLp (⇑F₀) 6 volume) (F₁ : L2Field (Form (Form V₂)))
    (G₀ : L2Field (Form V₃)) (G₁ : L2Field (Form (Form V₃)))
    (h₁ : ∀ᵐ x, G₀ x = formAct β (φ x) (F₀ x))
    (h₂ : ∀ᵐ x, ∀ i j, G₁ x i j = β (Q x i) (F₀ x j) + β (φ x) (F₁ x i j)) :
    ‖G₀‖ ≤ c * m * ‖F₀‖ ∧ ‖G₁‖ ≤ c * ((eLpNorm q 3 volume).toReal *
      (eLpNorm (⇑F₀) 6 volume).toReal) + c * m * ‖F₁‖ := by
  constructor
  · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h₁] with x hx
    rw [hx]
    exact (formAct_le hc hβ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hφ x) hc) (norm_nonneg _))
  · rw [Lp.norm_def, Lp.norm_def]
    refine product_two hc (mul_nonneg hc hm) m₃ m₆ (Lp.memLp F₁) ?_
    filter_upwards [h₂, hq] with x hx hy
    exact test_gradient_le hc hβ (hφ x) _ _ _ fun i j => by rw [hx, hy]

/-- The sixth norm of the value. -/
theorem value_six (F : H1 ℝ (Form V₂)) : MemLp (⇑F.value) 6 volume ∧
    (eLpNorm (⇑F.value) 6 volume).toReal ≤ Elliptic.S * ‖F.gradient‖ := by
  obtain ⟨m₆, n₆, -⟩ := F.l6
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) n₆
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal sobolev_nonneg, toReal_enorm] at h
  exact ⟨m₆, h⟩

/-- The supremum of a test function. -/
theorem test_bound (φ : Test V₁) (x : X) : ‖φ x‖ ≤ Elliptic.C_X * ‖Elliptic.X.test ℝ φ‖ := by
  have h := Elliptic.X.norm_representative_le (Elliptic.X.test ℝ φ) x
  rwa [Elliptic.X.representative_test] at h

/-- The coordinate estimate for test functions. -/
theorem test_action_le {β : V₁ →L[ℝ] V₂ →L[ℝ] V₃} {c : ℝ} (hc : 0 ≤ c)
    (hβ : ∀ a b, ‖β a b‖ ≤ c * ‖a‖ * ‖b‖) (φ : Test V₁) {F : H1 ℝ (Form V₂)} {G : H1 ℝ (Form V₃)}
    (h₁ : ∀ᵐ x, G.value x = formAct β (φ x) (F.value x))
    (h₂ : ∀ᵐ x, ∀ i j, G.gradient x i j =
      β (classicalGradient φ x i) (F.value x j) + β (φ x) (F.gradient x i j)) :
    ‖G‖ ≤ c * actionConstant * ‖Elliptic.X.test ℝ φ‖ * ‖F‖ := by
  have p₀ : 0 ≤ ‖Elliptic.X.test ℝ φ‖ := norm_nonneg _
  obtain ⟨m₃, n₃⟩ := gradient_three (Elliptic.X.test ℝ φ)
  obtain ⟨m₆, n₆⟩ := value_six F
  obtain ⟨hv, hr⟩ := product_class_le hc (mul_nonneg Elliptic.C_X_pos.le p₀) hβ (test_bound φ)
    (Elliptic.X.ofTest_gradient ℝ φ) m₃ F.value m₆ F.gradient G.value G.gradient h₁ h₂
  have h := action_arith hc p₀ sobolev_nonneg (norm_nonneg F.value) ENNReal.toReal_nonneg hv hr
    n₃ n₆
  rw [← H1.norm_eq G, ← H1.norm_eq F] at h
  exact h

theorem form_ext {F G : H1 ℝ (Form V₃)} (h : ∀ᵐ x, F.value x = G.value x) : F = G :=
  H1.ext (Lp.ext h)

section Uniqueness

variable {β : V₁ →L[ℝ] V₂ →L[ℝ] V₃} {z w : X → V₁} {F : X → Form V₂} {G G' : H1 ℝ (Form V₃)}

omit [FiniteDimensional ℝ V₁] in
theorem product_unique (h : ∀ᵐ x, G.value x = formAct β (z x) (F x))
    (h' : ∀ᵐ x, G'.value x = formAct β (z x) (F x)) : G = G' :=
  form_ext (by filter_upwards [h, h'] with x h₁ h₂ using h₁.trans h₂.symm)

omit [FiniteDimensional ℝ V₁] in
theorem product_add (h : ∀ᵐ x, G.value x = formAct β (z x) (F x))
    (h' : ∀ᵐ x, G'.value x = formAct β (w x) (F x)) :
    ∀ᵐ x, (G + G').value x = formAct β (z x + w x) (F x) := by
  rw [value_add_H]
  filter_upwards [h, h', Lp.coeFn_add G.value G'.value] with x h₁ h₂ h₃
  rw [h₃, Pi.add_apply, h₁, h₂, map_add, _root_.add_apply]

omit [FiniteDimensional ℝ V₁] in
theorem product_smul (a : ℝ) (h : ∀ᵐ x, G.value x = formAct β (z x) (F x)) :
    ∀ᵐ x, (a • G).value x = formAct β (a • z x) (F x) := by
  rw [value_smul_H]
  filter_upwards [h, Lp.coeFn_smul a G.value] with x h₁ h₂
  rw [h₂, Pi.smul_apply, h₁, map_smul, _root_.smul_apply]

end Uniqueness

/-- The products with test functions depend linearly on the test function. -/
theorem test_linear (β : V₁ →L[ℝ] V₂ →L[ℝ] V₃) :
    ∃ T : Test V₁ →ₗ[ℝ] H1 ℝ (Form V₂) →L[ℝ] H1 ℝ (Form V₃), ∀ (φ : Test V₁) (F : H1 ℝ (Form V₂)),
      (∀ᵐ x, (T φ F).value x = formAct β (φ x) (F.value x)) ∧
      ∀ᵐ x, ∀ i j, (T φ F).gradient x i j =
        β (classicalGradient φ x i) (F.value x j) + β (φ x) (F.gradient x i j) := by
  choose T hT using test_action (V₂ := V₂) (V₃ := V₃) β
  have hadd (φ ψ : Test V₁) : T (φ + ψ) = T φ + T ψ := ContinuousLinearMap.ext fun F =>
    product_unique (z := fun x => φ x + ψ x) (hT (φ + ψ) F).1 (product_add (hT φ F).1 (hT ψ F).1)
  have hsmul (a : ℝ) (φ : Test V₁) : T (a • φ) = a • T φ := ContinuousLinearMap.ext fun F =>
    product_unique (z := fun x => a • φ x) (hT (a • φ) F).1 (product_smul a (hT φ F).1)
  exact ⟨⟨⟨T, hadd⟩, hsmul⟩, hT⟩

/-- Extension of a bounded family of operators from a dense range. -/
theorem extension_exists {E₀ E₁ P Q : Type*} [AddCommGroup E₀] [Module ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] (T : E₀ →ₗ[ℝ] P →L[ℝ] Q)
    (e : E₀ →ₗ[ℝ] E₁) (hd : DenseRange e) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x F, ‖T x F‖ ≤ C * ‖e x‖ * ‖F‖) :
    ∃ A : E₁ →L[ℝ] P →L[ℝ] Q, ∀ x F, A (e x) F = T x F := by
  have h (x : E₀) : ‖T x‖ ≤ C * ‖e x‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _)) (hb x)
  exact ⟨T.extendOfNorm e, fun x F => by rw [LinearMap.extendOfNorm_eq hd ⟨C, h⟩]⟩

set_option maxHeartbeats 800000 in
/-- The action extends to a bounded linear map of `X` into the operators on `H¹`. -/
theorem action_exists (β : V₁ →L[ℝ] V₂ →L[ℝ] V₃) :
    ∃ A : Elliptic.X ℝ V₁ →L[ℝ] H1 ℝ (Form V₂) →L[ℝ] H1 ℝ (Form V₃),
      ∀ (φ : Test V₁) (F : H1 ℝ (Form V₂)),
        (∀ᵐ x, (A (Elliptic.X.test ℝ φ) F).value x = formAct β (φ x) (F.value x)) ∧
        ∀ᵐ x, ∀ i j, (A (Elliptic.X.test ℝ φ) F).gradient x i j =
          β (classicalGradient φ x i) (F.value x j) + β (φ x) (F.gradient x i j) := by
  obtain ⟨T, hT⟩ := test_linear (V₂ := V₂) (V₃ := V₃) β
  have hn := ContinuousLinearMap.opNorm_nonneg β
  have hb (φ : Test V₁) (F : H1 ℝ (Form V₂)) :
      ‖T φ F‖ ≤ ‖β‖ * actionConstant * ‖Elliptic.X.test ℝ φ‖ * ‖F‖ :=
    test_action_le hn β.le_opNorm₂ φ (hT φ F).1 (hT φ F).2
  obtain ⟨A, hA⟩ := extension_exists (E₀ := Test V₁) (E₁ := Elliptic.X ℝ V₁)
    (P := H1 ℝ (Form V₂)) (Q := H1 ℝ (Form V₃)) (C := ‖β‖ * actionConstant) T (Elliptic.X.test ℝ)
    Elliptic.X.test_dense (mul_nonneg hn actionConstant_nonneg) hb
  refine ⟨A, fun φ F => ?_⟩
  rw [hA]
  exact hT φ F

/-- The operators `F ↦ β(v,F)` for `v` of class `X`. -/
def action (β : V₁ →L[ℝ] V₂ →L[ℝ] V₃) :
    Elliptic.X ℝ V₁ →L[ℝ] H1 ℝ (Form V₂) →L[ℝ] H1 ℝ (Form V₃) := (action_exists β).choose

theorem action_test (β : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (φ : Test V₁) (F : H1 ℝ (Form V₂)) :
    (∀ᵐ x, (action β (Elliptic.X.test ℝ φ) F).value x = formAct β (φ x) (F.value x)) ∧
    ∀ᵐ x, ∀ i j, (action β (Elliptic.X.test ℝ φ) F).gradient x i j =
      β (classicalGradient φ x i) (F.value x j) + β (φ x) (F.gradient x i j) :=
  (action_exists β).choose_spec φ F

/-- Continuous functions vanishing at infinity are bounded. -/
def zeroBounded (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ZeroAtInftyContinuousMap X V →ₗᵢ[ℝ] (X →ᵇ V) where
  toFun f := f.toBCF
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- The continuous representative as a bounded continuous function. -/
def boundedL (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    Elliptic.X ℝ V →L[ℝ] (X →ᵇ V) :=
  (zeroBounded V).toContinuousLinearMap.comp (Elliptic.X.representativeL ℝ V)

theorem boundedL_apply (v : Elliptic.X ℝ V₁) (x : X) : boundedL V₁ v x = v.representative x := rfl

/-- The value of a class in `H¹`. -/
def valueH (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    H1 ℝ W →L[ℝ] L2Field W := Elliptic.previousSlot (ContinuousLinearMap.id ℝ (L2Field W))

theorem valueH_apply (F : H1 ℝ V₁) : valueH V₁ F = F.value := rfl

/-- The value is the pointwise product with the continuous representative. -/
theorem action_value (β : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (v : Elliptic.X ℝ V₁) (F : H1 ℝ (Form V₂)) :
    valueH _ (action β v F) = productL2 (formAct β) (boundedL V₁ v) (valueH _ F) := by
  have h₁ : Continuous fun v : Elliptic.X ℝ V₁ => valueH _ (action β v F) :=
    (valueH _).continuous.comp ((action β).continuous.clm_apply continuous_const)
  have h₂ : Continuous fun v : Elliptic.X ℝ V₁ =>
      productL2 (formAct β) (boundedL V₁ v) (valueH _ F) :=
    ((productL2 (formAct β)).continuous.comp (boundedL V₁).continuous).clm_apply continuous_const
  refine congrFun (Elliptic.X.test_dense.equalizer h₁ h₂ (funext fun φ => Lp.ext ?_)) v
  filter_upwards [(action_test β φ F).1,
    productL2_ae (formAct β) (boundedL V₁ (Elliptic.X.test ℝ φ)) F.value] with x h h'
  refine h.trans (Eq.trans ?_ h'.symm)
  rw [boundedL_apply, Elliptic.X.representative_test]

/-- The value almost everywhere. -/
theorem action_ae (β : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (v : Elliptic.X ℝ V₁) (F : H1 ℝ (Form V₂)) :
    ∀ᵐ x, (action β v F).value x = formAct β (v.representative x) (F.value x) := by
  rw [← valueH_apply, action_value]
  exact productL2_ae (formAct β) (boundedL V₁ v) F.value

end Curvature.Coulomb
