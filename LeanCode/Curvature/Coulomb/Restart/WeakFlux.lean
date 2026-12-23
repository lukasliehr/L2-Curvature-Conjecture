import Curvature.Coulomb.Restart.Remainder

/-!
# The flux of the gauged connection

For Lemma `st:coulomb-restart:remainder`. For `v` of class `X` with values in the skew matrices the
rotation `O = e^v` of the continuous representative has the weak differential `O M(v)dv` in `L²`.
Test functions `v` satisfy this classically. Both sides are continuous in `v`, the first one for
uniform convergence and the second one in `L²`, so that the weak derivative passes to the limit.
Hence `O⁻¹ΓO + O⁻¹dO = dv + B(v,Γ)`.
-/

open Filter MeasureTheory Set Manifold IsManifold NormedSpace
open scoped ENNReal ContDiff Topology Manifold BoundedContinuousFunction RealInnerProductSpace
open scoped Matrix Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Elliptic (H1 Form L2Field)
open Elliptic.Gauge (series Dominated expCoeff expCoeff_dominated series_transfer series_exp
  exp_smooth adjoint fderiv_exponential exp_neg_mul C_apply)
open Einstein.Iteration (productL2 productL2_ae boundedClass boundedClass_ae)
open Sobolev (axis classicalGradient)
open Sobolev.Homogeneous (Test)

local notation "I" => 𝓘(ℝ, X)

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem exp_bounded (b : X →ᵇ A) (x : X) : (exp b) x = exp (b x) := by
  rw [← series_exp, ← series_exp]
  have h := series_transfer (T := b) (S := b x) expCoeff_dominated
    (BoundedContinuousFunction.evalCLM ℝ x) (ContinuousLinearMap.id ℝ A)
      fun n => BoundedContinuousFunction.pow_apply n b x
  exact h

/-- The chain rule for the exponential. -/
theorem exp_chain {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ι : V →L[ℝ] A)
    {φ : X → V} (hφ : ContDiff ℝ ∞ φ) (x v : X) : fderiv ℝ (fun x => exp (ι (φ x))) x v =
      exp (ι (φ x)) * Elliptic.Gauge.M (ι (φ x)) (ι (fderiv ℝ φ x v)) := by
  have hd : DifferentiableAt ℝ φ x := hφ.contDiffAt.differentiableAt (by simp)
  have he : HasFDerivAt (fun x => exp (ι (φ x)))
      ((fderiv ℝ (exp : A → A) (ι (φ x))).comp (ι.comp (fderiv ℝ φ x))) x :=
    ((exp_smooth.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp x
      (ι.hasFDerivAt.comp x hd.hasFDerivAt)
  rw [he.fderiv, ← fderiv_exponential]
  rfl

/-- The algebra of the flux identity. -/
theorem flux_algebra {z G D e g : A}
    (hg : g = Elliptic.Gauge.C z G + (Elliptic.Gauge.M z D - D))
    (he : e = exp z * Elliptic.Gauge.M z D) :
    exp (-z) * G * exp z + exp (-z) * e = D + g := by
  rw [hg, he, ← mul_assoc, exp_neg_mul, one_mul, C_apply]
  abel

end Algebra

theorem class_combination {W : Type*} [NormedAddCommGroup W] (a b c : L2Field W) :
    ∀ᵐ x, (a + (b - c)) x = a x + (b x - c x) := by
  filter_upwards [Lp.coeFn_add a (b - c), Lp.coeFn_sub b c] with x h₁ h₂
  rw [h₁, Pi.add_apply, h₂, Pi.sub_apply]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (β : Bilinear V V V) (ι : V →L[ℝ] Mat₃)

/-- The rotation `e^v` as a bounded continuous function. -/
def boundedExp (v : Elliptic.X ℝ V) : X →ᵇ Mat₃ :=
  exp (ι.compLeftContinuousBounded X (boundedL V v))

theorem boundedExp_apply (v : Elliptic.X ℝ V) (x : X) :
    boundedExp ι v x = exp (ι (v.representative x)) :=
  exp_bounded (ι.compLeftContinuousBounded X (boundedL V v)) x

theorem boundedExp_continuous : Continuous (boundedExp (V := V) ι) :=
  exp_smooth.continuous.comp
    ((ι.compLeftContinuousBounded X).continuous.comp (boundedL V).continuous)

/-- The differential `e^v M(v)dv` of the rotation. -/
def expGradient (v : Elliptic.X ℝ V) : L2Field (Form Mat₃) :=
  productL2 (formAct (ContinuousLinearMap.mul ℝ Mat₃)) (boundedExp ι v)
    (mapL ι (valueH _ (average β v (dX V v))))

theorem expGradient_continuous : Continuous (expGradient β ι) := by
  have h₁ : Continuous fun v : Elliptic.X ℝ V => average β v (dX V v) :=
    (average_smooth β).continuous.clm_apply (dX V).continuous
  exact ((productL2 (formAct (ContinuousLinearMap.mul ℝ Mat₃))).continuous.comp
    (boundedExp_continuous ι)).clm_apply ((mapL ι).continuous.comp ((valueH _).continuous.comp h₁))

variable {β ι} (hι : ∀ z Y, ι (β z Y) = adjoint (ι z) (ι Y))

include hι

theorem expGradient_ae (v : Elliptic.X ℝ V) : ∀ᵐ x, ∀ j, expGradient β ι v x j =
    exp (ι (v.representative x)) *
      Elliptic.Gauge.M (ι (v.representative x)) (ι (v.gradient x j)) := by
  filter_upwards [productL2_ae (formAct (ContinuousLinearMap.mul ℝ Mat₃)) (boundedExp ι v)
    (mapL ι (valueH _ (average β v (dX V v)))), mapL_ae ι (valueH _ (average β v (dX V v))),
      average_ae hι v (dX V v)] with x h₁ h₂ h₃ j
  rw [show expGradient β ι v x = _ from h₁, formAct_apply, h₂, formMap_apply, boundedExp_apply]
  exact congrArg _ (h₃ j)

/-- The classical gradient of the exponential of a test function. -/
theorem expGradient_test (φ : Test V) : ∀ᵐ x, expGradient β ι (Elliptic.X.test ℝ φ) x =
    classicalGradient (fun x => exp (ι (φ x))) x := by
  filter_upwards [expGradient_ae hι (Elliptic.X.test ℝ φ), Elliptic.X.ofTest_gradient ℝ φ]
    with x h₁ h₂
  refine PiLp.ext fun j => ?_
  rw [h₁, Elliptic.X.representative_test]
  refine (congrArg (fun q : Form V => exp (ι (φ x)) *
    Elliptic.Gauge.M (ι (φ x)) (ι (q j))) h₂).trans ?_
  exact (exp_chain ι φ.contDiff x (axis j)).symm

/-- The weak differential of the rotation. -/
theorem weak_exponential (S : CoordinateLeaf) (v : Elliptic.X ℝ V) :
    WeakCov S.g (function fun x => exp (ι (v.representative x)))
      (fieldOne (expGradient β ι v)) := by
  obtain ⟨φ, hφ⟩ := Elliptic.X.approximate v
  let T : Elliptic.X ℝ V → Lp Mat₃ ⊤ (volume : Measure X) := fun v => boundedClass (boundedExp ι v)
  have hT : Continuous T := boundedClass.continuous.comp (boundedExp_continuous ι)
  have ha (v : Elliptic.X ℝ V) : ∀ᵐ x, T v x = exp (ι (v.representative x)) := by
    filter_upwards [boundedClass_ae (boundedExp ι v)] with x hx
    exact hx.trans (boundedExp_apply ι v x)
  have hw (n : ℕ) : WeakCov S.g (function (T (Elliptic.X.test ℝ (φ n))))
      (fieldOne (expGradient β ι (Elliptic.X.test ℝ (φ n)))) := by
    have hs : ContDiff ℝ ∞ fun x => exp (ι (φ n x)) :=
      exp_smooth.comp (ι.contDiff.comp (φ n).contDiff)
    have h := (smooth_function.mpr hs.contMDiff).weak S.riem.toSmoothMetric
    rw [differential_eq S.riem.toSmoothMetric hs.contMDiff, differential_fieldOne] at h
    refine h.congr S.riem ((ae_density S.riem).mpr ?_) ((ae_density S.riem).mpr
      (fieldOne_congr ((expGradient_test hι (φ n)).mono fun _ hx => hx.symm)))
    filter_upwards [ha (Elliptic.X.test ℝ (φ n))] with x hx
    rw [Elliptic.X.representative_test] at hx
    exact congrArg (fun y : Mat₃ => function (fun _ : X => y) x) hx.symm
  have l₁ : Tendsto (fun n => T (Elliptic.X.test ℝ (φ n))) atTop (𝓝 (T v)) :=
    (hT.tendsto v).comp hφ
  have l₂ : Tendsto (fun n => expGradient β ι (Elliptic.X.test ℝ (φ n))) atTop
      (𝓝 (expGradient β ι v)) := ((expGradient_continuous β ι).tendsto v).comp hφ
  have h₁ := S.tendsto_slots (slotsZero Mat₃) l₁
  have h₂ := S.tendsto_slots (slotsOne Mat₃) l₂
  have hm₁ (n : ℕ) := (S.tendsto_slots (slotsZero Mat₃)
    (tendsto_const_nhds (x := T (Elliptic.X.test ℝ (φ n))))).1
  have hm₂ (n : ℕ) := (S.tendsto_slots (slotsOne Mat₃)
    (tendsto_const_nhds (x := expGradient β ι (Elliptic.X.test ℝ (φ n))))).1
  have hc : WeakCov S.g (function (T v)) (fieldOne (expGradient β ι v)) := by
    refine WeakCov.closed S.riem (p := ⊤) le_top le_rfl hw ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [slotArray_function] using hm₁
    · simpa only [slotArray_one] using hm₂
    · simpa only [slotArray_function] using h₁.1
    · simpa only [slotArray_one] using h₂.1
    · simpa only [slotArray_function] using h₁.2
    · simpa only [slotArray_one] using h₂.2
  refine hc.congr S.riem ((ae_density S.riem).mpr ?_) (.of_forall fun _ => rfl)
  filter_upwards [ha v] with x hx
  exact congrArg (fun y : Mat₃ => function (fun _ : X => y) x) hx

omit hι in
theorem gaugeFlux_value (v : Elliptic.X ℝ V) (Γ : H1 ℝ (Form V)) : (gaugeFlux β v Γ).value =
    (conjugation β v Γ).value + ((average β v (dX V v)).value - v.gradient) := by
  have h₁ := map_add (valueH (Form V)) (conjugation β v Γ) (average β v (dX V v) - dX V v)
  have h₂ := map_sub (valueH (Form V)) (average β v (dX V v)) (dX V v)
  exact h₁.trans (congrArg (fun q => valueH (Form V) (conjugation β v Γ) + q) h₂)

theorem gaugeFlux_ae (v : Elliptic.X ℝ V) (Γ : H1 ℝ (Form V)) : ∀ᵐ x, ∀ j,
    ι ((gaugeFlux β v Γ).value x j) =
      Elliptic.Gauge.C (ι (v.representative x)) (ι (Γ.value x j)) +
        (Elliptic.Gauge.M (ι (v.representative x)) (ι (v.gradient x j)) -
          ι (v.gradient x j)) := by
  rw [gaugeFlux_value]
  filter_upwards [conjugation_ae hι v Γ, average_ae hι v (dX V v), class_combination
    (conjugation β v Γ).value (average β v (dX V v)).value v.gradient] with x h₁ h₂ h₃ j
  rw [h₃]
  change ι ((conjugation β v Γ).value x j + ((average β v (dX V v)).value x j -
    v.gradient x j)) = _
  rw [map_add, map_sub]
  exact congrArg₂ (· + ·) (h₁ j) (congrArg (· - ι (v.gradient x j)) (h₂ j))

/-- The flux identity `O⁻¹ΓO + O⁻¹dO = dv + B(v,Γ)`. -/
theorem flux_identity (v : Elliptic.X ℝ V) (Γ : H1 ℝ (Form V)) : ∀ᵐ x, ∀ j,
    exp (-ι (v.representative x)) * ι (Γ.value x j) * exp (ι (v.representative x)) +
        exp (-ι (v.representative x)) * expGradient β ι v x j =
      ι (v.gradient x j) + ι ((gaugeFlux β v Γ).value x j) := by
  filter_upwards [gaugeFlux_ae hι v Γ, expGradient_ae hι v] with x h₁ h₂ j
  exact flux_algebra (h₁ j) (h₂ j)

end Curvature.Coulomb
