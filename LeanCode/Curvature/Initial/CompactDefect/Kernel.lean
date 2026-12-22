import Curvature.Initial.CompactDefect.Data
import Curvature.Initial.PhaseExponential

/-!
# The compact error kernel

Separate the amplitude error from the exponential difference, and
use the real phase comparison only for the latter.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Initial.CompactDefect.Data
open Angular (Sphere Space)
open ScalarAssembly (BallSupport Symbol inverse normalization_pos)
open Bounds (D)
open Differentiate (unit normalization)
open Inversion (flat)
open PhaseExponential (e)

variable (d : Data)

def errorKernel (x ξ : Space) :=
  e (‖ξ‖ * d.p (x,unit ξ)) * d.r (x,unit ξ) +
    (e (‖ξ‖ * d.p (x,unit ξ)) - e (‖ξ‖ * flat (x,unit ξ))) * d.b₀ (unit ξ)

theorem identity (f : D) (x : Space) :
    d.T f x - inverse (d.mul f) x = normalization • ∫ ξ, d.errorKernel x ξ * f.val ξ := by
  have he : inverse (d.mul f) x =
      Bounds.integral flat (fun _ => 1) (d.mul f).val x :=
    (Bounds.inverse (v := flat) _ (x := x) (fun _ => rfl)).symm
  rw [he]
  change Bounds.integral d.p d.symbol f.val x - _ = _
  rw [Bounds.integral,Bounds.integral,← smul_sub,← integral_sub
    (Bounds.section_integrable d.phase d.bounded f x)
    (Bounds.section_integrable Inversion.flat_smooth_phase.continuous.measurable
      (b := fun _ => (1:ℂ)) Symbol.one.bounded (d.mul f) x)]
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  filter_upwards [d.mul_ae f,Measure.ae_ne volume (0:Space)] with ξ hm hz
  have hh (r : ℝ) : Complex.I * (‖ξ‖:ℂ) * (r:ℂ) = ((‖ξ‖ * r : ℝ):ℂ) * Complex.I := by
    rw [Complex.ofReal_mul,mul_assoc,mul_comm Complex.I]
  simp only [Bounds.kernel,if_neg hz,smul_eq_mul,hm,errorKernel,symbol,e,hh]
  ring

theorem exterior (f : D) {x : Space} (hx : x ∉ K) :
    d.T f x - inverse (d.mul f) x = 0 := by
  rw [d.identity]
  simp [errorKernel,d.affine x hx,d.off x hx,flat]

theorem kernel_bound :
    ∀ᵐ x ∂volume, ∀ᵐ ξ ∂volume, ‖d.errorKernel x ξ‖ ≤
      d.remainderNorm + d.backgroundNorm * d.Q * ‖ξ‖ := by
  filter_upwards [d.remainder_ae] with x hx
  filter_upwards [hx,d.background_ae] with ξ hr hb
  have hh : ‖e (‖ξ‖ * d.p (x,unit ξ)) - e (‖ξ‖ * flat (x,unit ξ))‖ ≤ ‖ξ‖ * d.Q := by
    refine (PhaseExponential.bound _ _).trans ?_
    rw [← mul_sub,abs_mul,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (d.close x _) (norm_nonneg _)
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,show ‖e (‖ξ‖ * d.p (x,unit ξ))‖ = 1 from
    Complex.norm_exp_ofReal_mul_I _,one_mul]
  exact add_le_add hr ((mul_le_mul hh hb (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) d.nonneg)).trans_eq (by ring))

def size (R : ℝ) :=
  normalization * (d.remainderNorm * √(4*π * (R^3 / 3)) +
    d.backgroundNorm * d.Q * √(4*π * (R^5 / 5)))

theorem size_nonneg (R : ℝ) : 0 ≤ d.size R := by
  have := d.remainder_nonneg
  have := d.background_nonneg
  have := d.nonneg
  have := normalization_pos
  unfold size
  positivity

theorem pointwise {R : ℝ} (hR : 0 < R) {f : D} (hf : BallSupport f R) :
    ∀ᵐ x ∂volume, ‖d.T f x - inverse (d.mul f) x‖ ≤ d.size R * ‖f.val‖ := by
  filter_upwards [d.kernel_bound] with x hx
  rw [identity,norm_smul,Real.norm_of_nonneg normalization_pos.le,size,mul_assoc normalization]
  apply mul_le_mul_of_nonneg_left _ normalization_pos.le
  let c := d.backgroundNorm * d.Q
  let u := fun ξ => d.remainderNorm * (weight R 0 ξ * ‖f.val ξ‖)
  let v := fun ξ => c * (weight R 1 ξ * ‖f.val ξ‖)
  have hu : Integrable u volume := (weight_integrable R 0 f).const_mul _
  have hv : Integrable v volume := (weight_integrable R 1 f).const_mul _
  calc
    _ ≤ ∫ ξ, (u+v) ξ := by
      refine norm_integral_le_of_norm_le (hu.add hv) ?_
      filter_upwards [hf,hx] with ξ hs hk
      rw [norm_mul,Pi.add_apply]
      rcases le_or_gt ‖ξ‖ R with h|h
      · refine (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans_eq ?_
        simp only [u,v,c,weight,indicator_of_mem (mem_closedBall_zero_iff.mpr h),pow_zero,pow_one]
        ring
      simp [u,v,hs h]
    _ ≤ _ := by
      simp only [Pi.add_apply,integral_add hu hv]
      unfold u v c
      rw [integral_const_mul,integral_const_mul,add_mul,mul_assoc d.remainderNorm,
        mul_assoc (d.backgroundNorm * d.Q)]
      have h₀ := cauchy hR 0 f
      have h₁ := cauchy hR 1 f
      norm_num at h₀ h₁
      exact add_le_add (mul_le_mul_of_nonneg_left h₀ d.remainder_nonneg)
        (mul_le_mul_of_nonneg_left h₁ (mul_nonneg d.background_nonneg d.nonneg))

end Curvature.Initial.CompactDefect.Data
