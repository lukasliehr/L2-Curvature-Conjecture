import Curvature.Sharp.FrameComparison.Adjoint
import Curvature.Sharp.ClassicalWeak
import Curvature.Sobolev.ComplexTests
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Weak derivatives of the area weights

The derivative condition on the leaf enters here for the first
time. The reciprocal loses exactly two powers of the ellipticity
constant in the gradient estimate.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Real ContDiff
noncomputable section

namespace Curvature.Sharp.Frame

open Sobolev (L2Class axis Gradient HasWeakGradient)

def gradient (m : X → ℝ) (x : X) : X :=
  WithLp.toLp 2 fun i => fderiv ℝ m x (axis i)

def complexGradient (m : X → ℝ) (x : X) : Gradient 2 ℂ :=
  WithLp.toLp 2 fun i => (gradient m x i : ℂ)

theorem complexGradient_norm (m : X → ℝ) (x : X) :
    ‖complexGradient m x‖ = ‖gradient m x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (Complex.norm_real (gradient m x i))

theorem complexGradient_continuous {m : X → ℝ} (hm : ContDiff ℝ ∞ m) :
    Continuous (complexGradient m) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp <| continuous_pi fun i =>
    Complex.continuous_ofReal.comp
      ((hm.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i)))

theorem complexGradient_weak {m : X → ℝ} (hm : ContDiff ℝ ∞ m) :
    HasWeakGradient ⊤ (fun x => (m x : ℂ)) (complexGradient m) := by
  have hh (i : Fin 2) := (classical_weak (Ω := ⊤)
    (hm.of_le (by simp)).contDiffOn i).postcomp Complex.ofRealCLM
  exact ⟨(hh 0).source,hh⟩

namespace Leaf

variable {K : ℝ} (L : Leaf K)

theorem inv_density_smooth : ContDiff ℝ ∞ (fun x => (L.P.ρ x)⁻¹) :=
  L.P.density_smooth.inv fun x => (L.P.density_pos x).ne'

theorem inv_gradient (x : X) :
    gradient (fun y => (L.P.ρ y)⁻¹) x = -((L.P.ρ x)⁻¹ ^ 2) • gradient L.P.ρ x := by
  have h := (hasFDerivAt_inv (L.P.density_pos x).ne').comp x
    ((L.P.density_smooth.differentiable (by simp) x).hasFDerivAt)
  apply PiLp.ext
  intro i
  change fderiv ℝ ((fun r : ℝ => r⁻¹) ∘ L.P.ρ) x (axis i) =
    -((L.P.ρ x)⁻¹ ^ 2) * (fderiv ℝ L.P.ρ x (axis i))
  rw [h.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul,inv_pow,mul_comm]

theorem inv_gradient_bound (h : L.density) :
    eLpNorm (gradient (fun y => (L.P.ρ y)⁻¹)) 2 volume ≤ ENNReal.ofReal (K^3) := by
  have hh : eLpNorm (gradient L.P.ρ) 2 volume ≤ ENNReal.ofReal K := h
  rw [pow_succ,ENNReal.ofReal_mul (sq_nonneg _)]
  refine le_trans ?_ (mul_le_mul_right hh _)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
  rw [L.inv_gradient,norm_smul,norm_neg,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr (L.P.density_pos x).le) (L.inv_density_le x) 2)
    (norm_nonneg _)

theorem gradient_bound (h : L.density) :
    eLpNorm (gradient L.P.ρ) 2 volume ≤ ENNReal.ofReal (K^3) := by
  have he : K ≤ K^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ L.P.one_le (by decide : 1 ≤ 3)
  exact (show eLpNorm (gradient L.P.ρ) 2 volume ≤ ENNReal.ofReal K from h).trans
    (ENNReal.ofReal_le_ofReal he)

end Leaf
end Curvature.Sharp.Frame
