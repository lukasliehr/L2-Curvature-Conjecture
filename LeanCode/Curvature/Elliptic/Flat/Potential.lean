import Curvature.Analysis.CalderonZygmund.Strong
import Curvature.Elliptic.Flat.Curl
import Curvature.Strichartz.Potential
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Gradients of real Newton potentials

First part of Lemma `st:fd172-1:flat-source`. The gradient of the potential of a compact
smooth function is bounded by the fractional integral of order one. The Hessian of the
potential is the array of the Riesz multipliers.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Elliptic.Flat
open CZ
open Sobolev (axis)

/-- The classical gradient as a field. -/
def grad (u : X → ℝ) : Field := fun x => WithLp.toLp 2 fun i => D i u x

theorem grad_smooth {u : X → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (grad u) :=
  contDiff_euclidean.mpr fun i => D_smooth i hu

theorem parts {u φ : X → ℝ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (a : Fin 3) :
    ∫ x, u x * D a φ x = -∫ x, D a u x * φ x := by
  have hi {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      Integrable (fun x => f x * g x) volume :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi (D_smooth a hu) hφ hk)
    (hi hu (D_smooth a hφ) (D_support a hk)) (hi hu hφ hk)
    (fun x _ => hu.differentiable (by simp) x) fun x _ => hφ.differentiable (by simp) x

theorem grad_curl {u : X → ℝ} (hu : ContDiff ℝ ∞ u) : CurlFree (grad u) := by
  intro a c φ hφ hk
  change ∫ x, D c u x * D a φ x = ∫ x, D a u x * D c φ x
  rw [parts (D_smooth c hu) hφ hk,parts (D_smooth a hu) hφ hk,D_comm hu a c]

theorem grad_divergence {u : X → ℝ} (hu : ContDiff ℝ ∞ u) : Divergence (grad u) (laplacian u) := by
  intro φ hφ hk
  have hi {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      Integrable (fun x => f x * g x) volume :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  change ∫ x, ∑ a, D a u x * D a φ x = _
  rw [integral_finsetSum _ fun a _ => hi (D_smooth a hu) (D_smooth a hφ) (D_support a hk)]
  simp only [parts (D_smooth _ hu) hφ hk,laplacian,Finset.sum_mul]
  rw [integral_finsetSum _ fun a _ => hi (D_smooth a (D_smooth a hu)) hφ hk,Finset.sum_neg_distrib]

theorem enorm_toLp_le (v : Fin 3 → ℝ) : ‖(WithLp.toLp 2 v : X)‖ₑ ≤ ∑ i, ‖v i‖ₑ := by
  have h : (WithLp.toLp 2 v : X) = ∑ i, EuclideanSpace.single i (v i) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [h]
  refine (enorm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [← ofReal_norm,← ofReal_norm]
  exact congrArg ENNReal.ofReal (PiLp.norm_single 2 (fun _ : Fin 3 => ℝ) i (v i))

section Scalar

variable {h : X → ℝ} (hh : ContDiff ℝ ∞ h) (hk : HasCompactSupport h)
include hh hk

theorem gradient_absolute (x : X) : ‖grad (potential h) x‖ₑ ≤
    ENNReal.ofReal (3 * (4*π)⁻¹) * Strichartz.absolute 1 (fun x => (h x : ℂ)) x := by
  have hi (i : Fin 3) : ‖D i (potential h) x‖ₑ ≤
      ENNReal.ofReal (4*π)⁻¹ * Strichartz.absolute 1 (fun x => (h x : ℂ)) x := by
    rw [(potential_gradient hh hk i x).2,convolve_swap,Strichartz.absolute,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    dsimp only
    rw [enorm_smul,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' ?_ (le_of_eq ?_)
    · rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hz : x - y = 0
      · rw [hz,G_zero,norm_zero]
        exact mul_nonneg (by positivity) (Strichartz.kernel_nonneg _ _)
      · rw [Strichartz.kernel_away _ hz,dim,Real.norm_eq_abs]
        refine (G_abs i _).trans (le_of_eq ?_)
        rw [show (1:ℝ) - ((3:ℕ):ℝ) = -((2:ℕ):ℝ) by norm_num,Real.rpow_neg (norm_nonneg _),
          Real.rpow_natCast]
    · rw [← ofReal_norm,← ofReal_norm,Complex.norm_real]
  refine (enorm_toLp_le _).trans ((Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    ENNReal.ofReal_mul zero_le_three,ENNReal.ofReal_ofNat]
  rfl

end Scalar

section Exponent

/-- The source exponent `3p / (3 + p)`. -/
@[irreducible] def source (p : ℝ) : ℝ := 3*p / (3+p)

variable {p : ℝ}

theorem source_range (hp : 3/2 < p) : 1 < source p ∧ source p < 3 := by
  have h : 0 < 3 + p := by linarith
  rw [source]
  exact ⟨(one_lt_div h).mpr (by linarith),(div_lt_iff₀ h).mpr (by linarith)⟩

theorem source_target (hp : 3/2 < p) : Strichartz.target 3 1 (source p) = p := by
  have h : 3 + p ≠ 0 := by linarith
  have h' : (3:ℝ) - 1 * source p ≠ 0 := by linarith [(source_range hp).2]
  rw [Strichartz.target,div_eq_iff (by exact_mod_cast h'),source]
  push_cast
  field_simp
  ring

/-- The values used by the text. -/
theorem source_values : source (14/9) = 42/41 ∧ source 2 = 6/5 ∧ source 3 = 3/2 ∧ source 6 = 2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [source]

def scalarCost (p : ℝ) : ℝ := 3 * (4*π)⁻¹ * Strichartz.hlsCost X 1 (source p)

/-- The bound of the scalar source operator on tests. -/
theorem scalar_bound (hp : 3/2 < p) {h : X → ℝ} (hh : ContDiff ℝ ∞ h) (hk : HasCompactSupport h) :
    eLpNorm (grad (potential h)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (scalarCost p) * eLpNorm h (ENNReal.ofReal (source p)) volume := by
  have hr := source_range hp
  have hm : MemLp h (ENNReal.ofReal (source p)) volume :=
    hh.continuous.memLp_of_hasCompactSupport hk
  have hb := Strichartz.hls_extended (E := X) (α := 1) (p := source p) one_pos
    (by rw [dim]; norm_num) hr.1 (by rw [dim]; norm_num; exact hr.2) hm.ofReal
  rw [dim,source_target hp] at hb
  have he : eLpNorm (fun x => (h x : ℂ)) (ENNReal.ofReal (source p)) volume =
      eLpNorm h (ENNReal.ofReal (source p)) volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => Complex.norm_real _)
  refine (eLpNorm_mono_enorm (g := fun x => ENNReal.ofReal (3 * (4*π)⁻¹) *
    Strichartz.absolute 1 (fun x => (h x : ℂ)) x) fun x => ?_).trans ?_
  · rw [enorm_eq_self]
    exact gradient_absolute hh hk x
  · have h0 : 0 < p := by linarith
    have hc (f : X → ℝ≥0∞) (c : ℝ) : eLpNorm (fun x => ENNReal.ofReal c * f x) (ENNReal.ofReal p) volume =
        ENNReal.ofReal c * eLpNorm f (ENNReal.ofReal p) volume := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr h0).ne' ENNReal.ofReal_ne_top,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr h0).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal h0.le]
      simp only [enorm_eq_self,ENNReal.mul_rpow_of_nonneg _ _ h0.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg h0.le ENNReal.ofReal_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,mul_one_div_cancel h0.ne',
        ENNReal.rpow_one]
    rw [hc,scalarCost,ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 3 * (4*π)⁻¹),mul_assoc,← he]
    exact mul_le_mul_right hb _

end Exponent

end Curvature.Elliptic.Flat
