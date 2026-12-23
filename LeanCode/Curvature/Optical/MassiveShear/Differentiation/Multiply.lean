import Curvature.Optical.Estimates.Dominated
import Curvature.Sharp.Setting.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Bounded coefficients on paths of square integrable classes

For `st:a19-massive-shear:differentiation`. A bounded continuous coefficient on `[0,S] × ℝ²` acts on
the continuous paths with values in `L²`, and this action is bounded linear in the coefficient.
Continuity in time holds by dominated convergence, although the multiplication operators need not be
continuous in the operator norm.
-/

open Filter MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)
open Sobolev (L2Class)


section Paths

variable {J A E F : Type} [TopologicalSpace J] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : J → A →L[ℝ] E →L[ℝ] F} {C : ℝ}

/-- A bounded and strongly continuous family of bilinear maps acts continuously along a path. -/
theorem path_continuous (hb : ∀ t, ‖τ t‖ ≤ C) (hc : ∀ a e, Continuous fun t => τ t a e) (a : A)
    (h : C(J,E)) : Continuous fun t => τ t a (h t) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h₁ : Tendsto (fun s => τ s a (h s - h t)) (𝓝 t) (𝓝 0) := by
    have h₂ := ((h.continuous.tendsto t).sub_const (h t)).norm.const_mul (C * ‖a‖)
    rw [sub_self,norm_zero,mul_zero] at h₂
    exact squeeze_zero_norm (fun s => ((τ s a).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((τ s).le_of_opNorm_le (hb s) a) (norm_nonneg _))) h₂
  have h₂ := h₁.add ((hc a (h t)).tendsto t)
  simpa only [ContinuousAt,map_sub,sub_add_cancel,zero_add] using h₂

variable [CompactSpace J]

/-- The action of a family of bilinear maps on continuous paths. -/
def pathAction (hC : 0 ≤ C) (hb : ∀ t, ‖τ t‖ ≤ C) (hc : ∀ a e, Continuous fun t => τ t a e) :
    A →L[ℝ] C(J,E) →L[ℝ] C(J,F) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
    (fun a h => ⟨fun t => τ t a (h t),path_continuous hb hc a h⟩)
    (fun a b h => ContinuousMap.ext fun t => by simp)
    (fun c a h => ContinuousMap.ext fun t => by simp)
    (fun a h k => ContinuousMap.ext fun t => map_add (τ t a) (h t) (k t))
    (fun c a h => ContinuousMap.ext fun t => map_smul (τ t a) c (h t))) C fun a h =>
      (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
        ((τ t).le_of_opNorm₂_le_of_le (hb t) le_rfl (h.norm_coe_le_norm t))

theorem pathAction_apply (hC : 0 ≤ C) (hb : ∀ t, ‖τ t‖ ≤ C)
    (hc : ∀ a e, Continuous fun t => τ t a e) (a : A) (h : C(J,E)) (t : J) :
    pathAction hC hb hc a h t = τ t a (h t) := rfl

end Paths

variable {J U V V' : Type} [TopologicalSpace J] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (β : U →L[ℝ] V →L[ℝ] V')

theorem product_mem (a : X →ᵇ U) (h : L2Class 2 V) : MemLp (fun y => β (a y) (h y)) 2 := by
  refine (Lp.memLp h).of_le_mul (c := ‖β‖ * ‖a‖) ?_ (.of_forall fun y =>
    (β (a y)).le_of_opNorm_le (β.le_opNorm_of_le (a.norm_coe_le_norm y)) _)
  exact β.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
    (a.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable h))

/-- The product of a bounded continuous coefficient and a square integrable class. -/
def product (a : X →ᵇ U) (h : L2Class 2 V) : L2Class 2 V' := (product_mem β a h).toLp _

theorem product_ae (a : X →ᵇ U) (h : L2Class 2 V) :
    ⇑(product β a h) =ᵐ[volume] fun y => β (a y) (h y) := (product_mem β a h).coeFn_toLp

theorem product_le (a : X →ᵇ U) (h : L2Class 2 V) : ‖product β a h‖ ≤ ‖β‖ * ‖a‖ * ‖h‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [product_ae β a h] with y hy
  exact (congrArg norm hy).trans_le ((β (a y)).le_of_opNorm_le
    (β.le_opNorm_of_le (a.norm_coe_le_norm y)) _)

/-- Multiplication of square integrable classes by bounded continuous coefficients. -/
def times : (X →ᵇ U) →L[ℝ] L2Class 2 V →L[ℝ] L2Class 2 V' :=
  (LinearMap.mk₂ ℝ (product β)
    (fun a b h => Lp.ext <| (product_ae β _ h).trans <| EventuallyEq.symm <| by
      filter_upwards [Lp.coeFn_add (product β a h) (product β b h),product_ae β a h,
        product_ae β b h] with y h₀ h₁ h₂
      rw [h₀,Pi.add_apply,h₁,h₂,BoundedContinuousFunction.add_apply,map_add,add_apply])
    (fun c a h => Lp.ext <| (product_ae β _ h).trans <| EventuallyEq.symm <| by
      filter_upwards [Lp.coeFn_smul c (product β a h),product_ae β a h] with y h₀ h₁
      rw [h₀,Pi.smul_apply,h₁,BoundedContinuousFunction.smul_apply,map_smul,smul_apply])
    (fun a h k => Lp.ext <| (product_ae β _ _).trans <| EventuallyEq.symm <| by
      filter_upwards [Lp.coeFn_add (product β a h) (product β a k),product_ae β a h,
        product_ae β a k,Lp.coeFn_add h k] with y h₀ h₁ h₂ h₃
      rw [h₀,Pi.add_apply,h₁,h₂,h₃,Pi.add_apply,map_add])
    (fun c a h => Lp.ext <| (product_ae β _ _).trans <| EventuallyEq.symm <| by
      filter_upwards [Lp.coeFn_smul c (product β a h),product_ae β a h,Lp.coeFn_smul c h]
        with y h₀ h₁ h₂
      rw [h₀,Pi.smul_apply,h₁,h₂,Pi.smul_apply,map_smul])).mkContinuous₂ ‖β‖ (product_le β)

theorem times_ae (a : X →ᵇ U) (h : L2Class 2 V) :
    ⇑(times β a h) =ᵐ[volume] fun y => β (a y) (h y) := product_ae β a h

theorem times_norm : ‖times β‖ ≤ ‖β‖ := LinearMap.mkContinuous₂_norm_le _ (norm_nonneg β) _

/-- The coefficient at one time. -/
def slice (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] (t : J) :
    (J × X →ᵇ U) →L[ℝ] (X →ᵇ U) :=
  LinearMap.mkContinuous
    { toFun := fun a => a.compContinuous ⟨fun y => (t,y),by fun_prop⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun a => by
    rw [one_mul]
    exact a.norm_compContinuous_le _

theorem slice_apply (a : J × X →ᵇ U) (t : J) (y : X) : slice U t a y = a (t,y) := rfl

theorem slice_norm (t : J) : ‖slice U t‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For a fixed class the product is continuous in time. -/
theorem times_strong [FirstCountableTopology J] (a : J × X →ᵇ U) (h : L2Class 2 V) :
    Continuous fun t => times β (slice U t a) h := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hb : Integrable (fun y => (2 * (‖β‖ * ‖a‖)) ^ 2 * ‖h y‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)).const_mul _
  refine Optical.dominated_l2 (l := 𝓝 t) (u := fun s y => β (slice U s a y) (h y))
    (fun s => product_mem β (slice U s a) h) (product_mem β (slice U t a) h)
    (.of_forall fun y => ?_) hb (.of_forall fun s => .of_forall fun y => ?_)
  · have h₁ : Continuous fun s : J => β (a (s,y)) (h y) :=
      (β.continuous.comp (a.continuous.comp (by fun_prop))).clm_apply continuous_const
    exact h₁.tendsto t
  · rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h₁ (s : J) : ‖β (a (s,y)) (h y)‖ ≤ ‖β‖ * ‖a‖ * ‖h y‖ :=
      (β (a (s,y))).le_of_opNorm_le (β.le_opNorm_of_le (a.norm_coe_le_norm (s,y))) (h y)
    refine (norm_sub_le _ _).trans ((add_le_add (h₁ s) (h₁ t)).trans_eq ?_)
    ring

theorem times_slice_norm (t : J) : ‖(times β).comp (slice U t)‖ ≤ ‖β‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (times_norm β) (slice_norm t)
    (norm_nonneg _) (norm_nonneg β)).trans_eq (mul_one _))

variable [FirstCountableTopology J] [CompactSpace J]

/-- The action of a coefficient on continuous paths, linear in the coefficient. -/
def multiply (J : Type) [TopologicalSpace J] [FirstCountableTopology J] [CompactSpace J]
    (β : U →L[ℝ] V →L[ℝ] V') : (J × X →ᵇ U) →L[ℝ] C(J,L2Class 2 V) →L[ℝ] C(J,L2Class 2 V') :=
  pathAction (τ := fun t => (times β).comp (slice U t)) (norm_nonneg β)
    (times_slice_norm β) (times_strong β)

theorem multiply_apply (a : J × X →ᵇ U) (h : C(J,L2Class 2 V)) (t : J) :
    multiply J β a h t = times β (slice U t a) (h t) := rfl

/-- A bounded family times a fixed square integrable weight. -/
def spread (J V : Type) [TopologicalSpace J] [FirstCountableTopology J] [CompactSpace J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (ρ : L2Class 2 ℝ) :
    (J × X →ᵇ V) →L[ℝ] C(J,L2Class 2 V) :=
  (multiply J (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).flip).flip (ContinuousMap.const J ρ)

theorem spread_ae (ρ : L2Class 2 ℝ) (g : J × X →ᵇ V) (t : J) :
    ⇑(spread J V ρ g t) =ᵐ[volume] fun y => ρ y • g (t,y) := times_ae _ (slice V t g) ρ

end Curvature.Optical.MassiveShear.Differentiation
