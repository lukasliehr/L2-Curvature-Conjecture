import Curvature.Elliptic.Space.Fourier
import Curvature.Elliptic.Space.Density

/-!
# The two-derivative pointwise inequality on the test space

Adding a positive tolerance to both derivative sizes before choosing the
frequency radius covers both degenerate cases without dividing by zero.
-/

noncomputable section

open MeasureTheory Metric Set Filter FourierTransform
open scoped ENNReal Real Topology SchwartzMap LineDeriv ContDiff

namespace Curvature.Elliptic.Frequency

open Sobolev

private theorem constant_eq : C_X = (√π)⁻¹ + (2 * π * √π)⁻¹ := by
  rw [C_X, show (-1 / 2 : ℝ) = -(1/2) by ring, Real.rpow_neg Real.pi_pos.le,
    ← Real.sqrt_eq_rpow, show (3/2:ℝ) = 1 + 1/2 by ring, Real.rpow_add Real.pi_pos,
    Real.rpow_one, ← Real.sqrt_eq_rpow, mul_assoc]

private theorem optimal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (2 * π)⁻¹ * √(4 * π * (b/a)) * a + ((2 * π)^2)⁻¹ * √(4 * π / (b/a)) * b =
      C_X * √a * √b := by
  have hh : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [constant_eq,Real.sqrt_mul (by positivity),Real.sqrt_div (by positivity : 0 ≤ 4 * π),
    Real.sqrt_div hb.le,Real.sqrt_mul (by norm_num),hh]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, Real.sq_sqrt Real.pi_pos.le]
  ring

theorem optimize {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ R : ℝ, 0 < R →
      c ≤ (2*π)⁻¹ * √(4*π*R) * a + ((2*π)^2)⁻¹ * √(4*π/R) * b) :
    c ≤ C_X * √a * √b := by
  let F := fun ε : ℝ ↦ C_X * √(a+ε) * √(b+ε)
  have hc : Continuous F := by unfold F; fun_prop
  have ht := hc.continuousWithinAt (x := 0) (s := Ioi 0)
  rw [ContinuousWithinAt] at ht
  simp only [F,add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp := mem_Ioi.mp hε
  have h₁ : 0 < a + ε := by positivity
  have h₂ : 0 < b + ε := by positivity
  rw [← optimal h₁ h₂]
  exact (h _ (div_pos h₂ h₁)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp.le) (by positivity))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp.le) (by positivity)))

section Isometry
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def tupleMap (L : V →ₗᵢ[ℝ] W) : Form V →ₗᵢ[ℝ] Form W where
  toFun x := WithLp.toLp 2 fun i ↦ L (x i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [form_sq,form_sq]
    exact Finset.sum_congr rfl fun _ _ ↦ congrArg (· ^ 2) (L.norm_map _)

theorem gradient_map (L : V →ₗᵢ[ℝ] W) {f : Field V} (hf : ContDiff ℝ ∞ f) :
    classicalGradient (L ∘ f) = tupleMap L ∘ classicalGradient f := by
  funext x
  ext i
  rw [classicalGradient,fderiv_comp (g := ⇑L) _ L.toContinuousLinearMap.differentiableAt
    (hf.differentiable (by simp) _)]
  rw [show fderiv ℝ (⇑L) (f x) = L.toContinuousLinearMap from L.toContinuousLinearMap.fderiv]
  rfl

theorem gradient_isometry (L : V →ₗᵢ[ℝ] W) {f : Field V} (hf : ContDiff ℝ ∞ f) :
    eLpNorm (classicalGradient (L ∘ f)) 2 volume = eLpNorm (classicalGradient f) 2 volume ∧
    eLpNorm (classicalHessian (L ∘ f)) 2 volume = eLpNorm (classicalHessian f) 2 volume := by
  rw [classicalHessian, gradient_map L hf, gradient_map (tupleMap L) (classicalGradient_smooth hf)]
  exact ⟨eLpNorm_congr_norm_ae (Eventually.of_forall fun _ ↦ (tupleMap L).norm_map _),
    eLpNorm_congr_norm_ae (Eventually.of_forall fun _ ↦ (tupleMap (tupleMap L)).norm_map _)⟩

end Isometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem test_bound (φ : Homogeneous.Test V) (x : Point) :
    ‖φ x‖ ≤ C_X * √((eLpNorm (classicalGradient φ) 2 volume).toReal) *
      √((eLpNorm (classicalHessian φ) 2 volume).toReal) := by
  apply optimize ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  intro R hR
  let L : V →ₗᵢ[ℝ] Complexified V := Complexified.embed
  have hh := split_bound (f := L ∘ φ) (L.toContinuousLinearMap.contDiff.comp φ.contDiff)
    (φ.hasCompactSupport.comp_left (g := ⇑L) (map_zero L)) x hR
  obtain ⟨h₁,h₂⟩ := gradient_isometry L φ.contDiff
  rw [h₁,h₂, ← ofReal_norm, Function.comp_apply, L.norm_map] at hh
  have ha := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (2*π)⁻¹ * √(4*π*R))) (Homogeneous.gradient_mem φ).2.ne
  have hb := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ((2*π)^2)⁻¹ * √(4*π/R))) (X.test_hessian_mem φ).2.ne
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha,hb⟩) hh
  rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_add ha hb,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at he
  exact he

end Curvature.Elliptic.Frequency
