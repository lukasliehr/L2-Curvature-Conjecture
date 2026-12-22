import Curvature.FIO.Oscillation.Reciprocal
import Curvature.Wave.CompactPartial

/-!
# One integration by parts in a unit direction

For `fio:oscillation`, the compact directional derivative has zero
integral in both real components. The normalization of the reciprocal
moves one whole frequency factor outside the integral.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Oscillation
open Initial.PhaseExponential (e)

set_option maxHeartbeats 480000

variable {v : X} {P : X → ℝ} {u : X → ℂ} {L c : ℝ} {K : Set X}

theorem compact_dir_zero (hv : ‖v‖ = 1) (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    (∫ x, dir v u x) = 0 := by
  have hh := (smooth_dir v hu).continuous
  have hi := hh.integrable_of_hasCompactSupport (μ := volume) (hk.fderiv_apply ℝ v)
  have he (T : ℂ →L[ℝ] ℝ) : T (∫ x, dir v u x) = 0 := by
    rw [← T.integral_comp_comm hi]
    have hd (x : X) := T.hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt
    exact (Wave.integral_compact_directional hv
      (hk.comp_left (map_zero T)) (T.continuous.comp hh)
      (fun x => (hd x).hasLineDerivAt v)).2
  exact Complex.ext (he Complex.reCLM) (he Complex.imCLM)

theorem smooth_e : ContDiff ℝ ∞ e := by
  unfold e
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem dir_e (hp : ContDiff ℝ ∞ P) (v x : X) :
    dir v (e ∘ P) x = Complex.I * e (P x) * Complex.ofReal (dir v P x) := by
  have h := (Initial.PhaseExponential.derivative (P x)).hasFDerivAt.comp x
    (hp.differentiable (by simp) x).hasFDerivAt
  rw [dir,h.fderiv,dir]
  simp [Complex.real_smul,mul_comm]

/-- Oscillatory integral with a complex compact amplitude. -/
def integral (P : X → ℝ) (u : X → ℂ) := ∫ x, e (P x) * u x

theorem integrable (hp : ContDiff ℝ ∞ P) (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    Integrable (fun x => e (P x) * u x) volume :=
  ((smooth_e.comp hp).continuous.mul hu.continuous).integrable_of_hasCompactSupport hk.mul_left

theorem integral_le (hK : IsCompact K) (hk : tsupport u ⊆ K) {B : ℝ}
    (hu : ∀ x, ‖u x‖ ≤ B) (P : X → ℝ) :
    ‖integral P u‖ ≤ B * volume.real K := by
  have hz (x : X) (hx : x ∉ K) : e (P x) * u x = 0 := by
    have hu : u x = 0 := image_eq_zero_of_notMem_tsupport (mt (@hk x) hx)
    rw [hu,mul_zero]
  rw [integral,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun x _ => ?_
  rw [norm_mul,norm_e,one_mul]
  exact hu x

theorem advance (hv : ‖v‖ = 1) (hp : ContDiff ℝ ∞ P) (hL : 0 < L)
    (hc : 0 < c) (hl : ∀ x, c*L ≤ dir v P x)
    (hw : ContDiff ℝ ∞ (rate v P L)⁻¹) (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    L * ‖integral P u‖ = ‖integral P (dir v ((rate v P L)⁻¹ * u))‖ := by
  let w := (rate v P L)⁻¹
  let U := w * u
  have hU : ContDiff ℝ ∞ U := hw.mul hu
  have hs : HasCompactSupport U := hk.mul_left
  have hd : HasCompactSupport (dir v U) := hs.fderiv_apply ℝ v
  have he : dir v ((e ∘ P)*U) = fun x =>
      e (P x) * dir v U x + (Complex.I * (L:ℂ)) * (e (P x) * u x) := by
    rw [dir_mul v (smooth_e.comp hp) hU]
    funext x
    rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,Function.comp_apply,dir_e hp]
    have h₀ : dir v P x ≠ 0 := ((mul_pos hc hL).trans_le (hl x)).ne'
    have h₁ : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have h₂ : Complex.ofReal (dir v P x) ≠ 0 := Complex.ofReal_ne_zero.mpr h₀
    simp only [U,w,Pi.mul_apply,Pi.inv_apply,rate,Complex.ofReal_mul,Complex.ofReal_inv]
    field_simp
  have hz := compact_dir_zero (u := (e ∘ P) * U) hv ((smooth_e.comp hp).mul hU) hs.mul_left
  rw [he,integral_add (integrable hp (smooth_dir v hU) hd)
    ((integrable hp hu hk).const_mul _),integral_const_mul] at hz
  have h := congrArg norm (eq_neg_of_add_eq_zero_right hz)
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg hL.le,norm_neg] at h
  exact h

end Curvature.FIO.Oscillation
