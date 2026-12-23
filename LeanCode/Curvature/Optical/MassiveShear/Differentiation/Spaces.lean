import Curvature.Optical.MassiveShear.Differentiation.Multiply
import Curvature.Optical.MassiveShear.Differentiation.Translate
import Curvature.Parabolic.Fourier.Operators
import Curvature.Sobolev.OrderZero

/-!
# First order systems on the plane

For `st:a19-massive-shear:differentiation`. The two derivatives and the value map `H¹(ℝ²)` to `L²`
and commute with translations. A system `A_i∂_i+B` with bounded continuous coefficients is therefore
a bounded map, and translating its coefficients preserves its solvability with the same constant.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal Real Topology ContDiff SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)
open Sobolev (L2Class Hs kernel axis)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem class_ext {f g : L2Class 2 W} (h : (𝓕 f : L2Class 2 W) =ᵐ[volume] (𝓕 g : L2Class 2 W)) :
    f = g := (Lp.fourierTransformₗᵢ X W).injective (Lp.ext h)

/-- The symbol of a first derivative. -/
def symbol (i : Fin 2) (ξ : X) : ℂ := 2 * π * Complex.I * ξ i

theorem symbol_multiplier (i : Fin 2) : Parabolic.Multiplier (d := 2) 1 0 (symbol i) where
  measurable := by unfold symbol; fun_prop
  bound ξ := by
    rw [sub_zero,Real.rpow_one,symbol,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Complex.norm_real,Complex.norm_ofNat,Real.norm_of_nonneg Real.pi_pos.le]
    refine le_trans ?_ (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one :
      4 * π ^ 2 * ‖ξ‖ ^ 2 ≤ 1 + 4 * π ^ 2 * ‖ξ‖ ^ 2))
    rw [show 4 * π ^ 2 * ‖ξ‖ ^ 2 = (2 * π * ‖ξ‖) ^ 2 by ring,Real.sqrt_sq (by positivity)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ i) (by positivity)

/-- A first derivative as a map from `H¹` to `L²`. -/
def grad₁ (i : Fin 2) : Hs 1 2 W →L[ℂ] L2Class 2 W :=
  (Hs.zeroEquiv 2 W).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((symbol_multiplier i).op W)

/-- The inclusion of `H¹` into `L²`. -/
def value₁ : Hs 1 2 W →L[ℂ] L2Class 2 W := Hs.physical zero_le_one

theorem grad₁_frequency (i : Fin 2) (u : Hs 1 2 W) :
    (𝓕 (grad₁ i u) : L2Class 2 W) =ᵐ[volume] fun ξ => symbol i ξ • u.frequency ξ := by
  change (𝓕 (Hs.zeroEquiv 2 W ((symbol_multiplier i).op W u)) : L2Class 2 W) =ᵐ[volume] _
  rw [← Hs.physical_zero]
  exact (Hs.fourier_physical le_rfl _).trans ((symbol_multiplier i).frequency u)

theorem value₁_frequency (u : Hs 1 2 W) :
    (𝓕 (value₁ u) : L2Class 2 W) =ᵐ[volume] u.frequency := Hs.fourier_physical _ u

theorem grad₁_eq (i : Fin 2) (u : Hs 1 2 W) : (𝓕 (grad₁ i u) : L2Class 2 W) =ᵐ[volume]
    fun ξ => symbol i ξ • (𝓕 (value₁ u) : L2Class 2 W) ξ := by
  filter_upwards [grad₁_frequency i u,value₁_frequency u] with ξ h₁ h₂
  rw [h₁,h₂]

theorem value₁_translate (a : X) (u : Hs 1 2 W) :
    value₁ (Parabolic.translate 1 a W u) = translate a (value₁ u) := by
  refine class_ext ((value₁_frequency _).trans ((Parabolic.translate_frequency 1 a u).trans ?_))
  filter_upwards [fourier_translate a (value₁ u),value₁_frequency u] with ξ h₁ h₂
  rw [h₁,h₂]
  rfl

theorem grad₁_translate (i : Fin 2) (a : X) (u : Hs 1 2 W) :
    grad₁ i (Parabolic.translate 1 a W u) = translate a (grad₁ i u) := by
  refine class_ext ((grad₁_frequency i _).trans ?_)
  filter_upwards [fourier_translate a (grad₁ i u),grad₁_frequency i u,
    Parabolic.translate_frequency 1 a u] with ξ h₁ h₂ h₃
  rw [h₁,h₂,h₃,smul_comm]
  rfl

theorem translate_cancel (a : X) (u : Hs 1 2 W) :
    Parabolic.translate 1 a W (Parabolic.translate 1 (-a) W u) = u := by
  refine Hs.physical_injective zero_le_one ?_
  change value₁ _ = value₁ u
  rw [value₁_translate,value₁_translate,translate_add,neg_add_cancel,translate_zero]

theorem grad₁_schwartz (i : Fin 2) (φ : 𝓢(X,W)) :
    grad₁ i (Hs.ofSchwartz 1 φ) = (∂_{axis i} φ).toLp 2 := by
  refine class_ext ((grad₁_frequency i _).trans ?_)
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [Hs.frequency_ofSchwartz 1 φ,(𝓕 (∂_{axis i} φ) : 𝓢(X,W)).coeFn_toLp 2]
    with ξ h₁ h₂
  rw [h₁,h₂,axis,Sobolev.schwartz_derivative,symbol,mul_smul,Complex.coe_smul]

theorem value₁_schwartz (φ : 𝓢(X,W)) : value₁ (Hs.ofSchwartz 1 φ) = φ.toLp 2 :=
  Hs.physical_ofSchwartz _ φ

variable {U₀ : Type} [NormedAddCommGroup U₀] [NormedSpace ℝ U₀] (β : U₀ →L[ℝ] W →L[ℝ] W)

/-- The first order system `A_i∂_i+B`. -/
def system (a : Fin 2 → X →ᵇ U₀) (b : X →ᵇ U₀) : Hs 1 2 W →L[ℝ] L2Class 2 W :=
  ∑ i, (times β (a i)).comp ((grad₁ i).restrictScalars ℝ) +
    (times β b).comp (value₁.restrictScalars ℝ)

theorem system_apply (a : Fin 2 → X →ᵇ U₀) (b : X →ᵇ U₀) (u : Hs 1 2 W) :
    system β a b u = ∑ i, times β (a i) (grad₁ i u) + times β b (value₁ u) := by
  simp only [system,add_apply,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars']

theorem system_ae (a : Fin 2 → X →ᵇ U₀) (b : X →ᵇ U₀) (u : Hs 1 2 W) :
    ⇑(system β a b u) =ᵐ[volume] fun y =>
      ∑ i, β (a i y) (grad₁ i u y) + β (b y) (value₁ u y) := by
  rw [system_apply,Fin.sum_univ_two]
  filter_upwards [Lp.coeFn_add (times β (a 0) (grad₁ 0 u) + times β (a 1) (grad₁ 1 u))
      (times β b (value₁ u)),Lp.coeFn_add (times β (a 0) (grad₁ 0 u)) (times β (a 1) (grad₁ 1 u)),
    times_ae β (a 0) (grad₁ 0 u),times_ae β (a 1) (grad₁ 1 u),times_ae β b (value₁ u)]
    with y h₁ h₂ h₃ h₄ h₅
  rw [h₁,Pi.add_apply,h₂,Pi.add_apply,h₃,h₄,h₅,Fin.sum_univ_two]

/-- Translating the coefficients conjugates the system by the translation. -/
theorem system_translate {a a' : Fin 2 → X →ᵇ U₀} {b b' : X →ᵇ U₀} {s : X}
    (ha : ∀ i y, a' i y = a i (y+s)) (hb : ∀ y, b' y = b (y+s)) (u : Hs 1 2 W) :
    system β a' b' (Parabolic.translate 1 s W u) = translate s (system β a b u) := by
  refine Lp.ext ((system_ae β a' b' _).trans (EventuallyEq.symm ?_))
  refine (translate_of (system_ae β a b u) s).trans ?_
  have h₁ (i : Fin 2) := translate_ae s (grad₁ i u)
  filter_upwards [h₁ 0,h₁ 1,translate_ae s (value₁ u)] with y h₂ h₃ h₄
  simp only [Fin.sum_univ_two,grad₁_translate,value₁_translate,ha,hb,h₂,h₃,h₄]

/-- Unique solvability in `H¹` with a constant. -/
structure Solvable (a : Fin 2 → X →ᵇ U₀) (b : X →ᵇ U₀) (C : ℝ) : Prop where
  bound : ∀ u : Hs 1 2 W, ‖u‖ ≤ C * ‖system β a b u‖
  onto : Function.Surjective (system β a b)

theorem Solvable.translate {a a' : Fin 2 → X →ᵇ U₀} {b b' : X →ᵇ U₀} {C : ℝ} {s : X}
    (h : Solvable β a b C) (ha : ∀ i y, a' i y = a i (y+s)) (hb : ∀ y, b' y = b (y+s)) :
    Solvable β a' b' C where
  bound u := by
    have h₁ := h.bound (Parabolic.translate 1 (-s) W u)
    rw [Parabolic.translate_norm] at h₁
    refine h₁.trans_eq (congrArg (C * ·) ?_)
    rw [← (Differentiation.translate s).norm_map,← system_translate β ha hb,translate_cancel]
  onto g := by
    obtain ⟨u,hu⟩ := h.onto (Differentiation.translate (-s) g)
    refine ⟨Parabolic.translate 1 s W u,?_⟩
    rw [system_translate β ha hb,hu,translate_add,neg_add_cancel,translate_zero]

end Curvature.Optical.MassiveShear.Differentiation
