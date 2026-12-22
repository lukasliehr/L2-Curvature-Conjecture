import Curvature.Initial.NarrowCap.Band
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The centre chart and the unweighted section bound

In `st:initial-coercivity:narrow-cap`, the section cut may be any
Borel subset of the frequency band. Unitarity controls the inverse
Fourier integral in its continuous representative. The Jacobian
formula then costs just the inverse square root of the lower bound.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.NarrowCap
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart lift)
open Coercivity (velocity gradient size smallDisk)
open Inversion (Seed)
open Bounds (Φ)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open FIO (Scalar)
open Differentiate (normalization)
open Fourier.Normalization (representative representative_apply)
open PhaseExponential (e)

structure Center (p : Seed) (ν : Sphere) (J : ℝ) : Prop where
  chart : ∃ U : Space ≃ₘ^1⟮𝓘(ℝ,Space),𝓘(ℝ,Space)⟯ Space, ⇑U = Φ p ν
  det : ∀ x, J ≤ |(fderiv ℝ (Φ p ν) x).det|

def kernel (p : Seed) (ν : Sphere) (f : Scalar) (x ξ : Space) :=
  (normalization : ℂ) * e ⟪Φ p ν x,ξ⟫ * f ξ

variable {ν : Sphere} {p : Seed} {J : ℝ} (h : Center p ν J)

private theorem square (g : Space → ℂ) :
    eLpNorm g 2 volume ^ 2 = ∫⁻ y, ‖g y‖ₑ ^ 2 := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := g) (μ := volume) (p := 2) two_ne_zero

include h in
theorem Center.smooth : ContDiff ℝ 1 (Φ p ν) := by
  obtain ⟨U,hu⟩ := h.chart
  rw [← hu]
  exact U.contMDiff.contDiff

include h in
theorem pullback_two (hj : 0 < J) (g : Space → ℂ) :
    eLpNorm (g ∘ Φ p ν) 2 volume ≤ ENNReal.ofReal (√J)⁻¹ * eLpNorm g 2 volume := by
  have hd (x : Space) (_ : x ∈ (univ : Set Space)) :
      HasFDerivWithinAt (Φ p ν) (fderiv ℝ (Φ p ν) x) univ x :=
    (h.smooth.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  have hb : Function.Bijective (Φ p ν) := by
    obtain ⟨U,hu⟩ := h.chart
    rw [← hu]
    exact U.bijective
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    MeasurableSet.univ hd hb.1.injOn (fun y => ‖g y‖ₑ ^ 2)
  rw [image_univ,hb.2.range_eq,setLIntegral_univ,setLIntegral_univ] at he
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [square,mul_pow,← ENNReal.ofReal_pow (by positivity),inv_pow,Real.sq_sqrt hj.le,
    square,he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [Function.comp_apply,← mul_assoc,← ENNReal.ofReal_mul (inv_pos.mpr hj).le]
  exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr
    ((one_le_inv_mul₀ hj).mpr (h.det x)))

theorem kernel_eq (p : Seed) (ν : Sphere) (f : Scalar) {E : Set Space}
    (hE : MeasurableSet E) (x : Space) :
    (∫ ξ in E, kernel p ν f x ξ) = representative 1 (E.indicator (⇑f)) (Φ p ν x) := by
  rw [← integral_indicator hE,representative_apply,Nat.cast_ofNat,
    Complex.real_smul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  by_cases he : ξ ∈ E
  · simp only [indicator_of_mem he,kernel,normalization,e,one_mul,
      smul_eq_mul,mul_assoc]
  simp [he]

theorem inverse_norm {u : Space → ℂ} (hi : Integrable u) (hm : MemLp u 2) :
    eLpNorm (representative 1 u) 2 volume = eLpNorm u 2 volume := by
  have he := (Coercivity.scalar_integrals hi hm).2.2
  rw [← eLpNorm_congr_ae he,← Lp.enorm_def,← ofReal_norm,FIO.frequency.symm.norm_map,
    ofReal_norm,Lp.enorm_def,eLpNorm_congr_ae hm.coeFn_toLp]

theorem integrable_cut (f : Scalar) {E : Set Space} (hE : MeasurableSet E) (he : volume E < ⊤) :
    Integrable (E.indicator (⇑f)) := by
  letI : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr he.ne
  have hi : IntegrableOn (⇑f) E volume := ((Lp.memLp f).restrict E).integrable (by norm_num)
  exact hi.integrable_indicator hE

include h in
theorem section_bound (hj : 0 < J) (f : Scalar) {E : Set Space}
    (hE : MeasurableSet E) (he : volume E < ⊤) :
    eLpNorm (fun x => ∫ ξ in E, kernel p ν f x ξ) 2 volume ≤
      ENNReal.ofReal ((√J)⁻¹ * ‖f‖) := by
  rw [show (fun x => ∫ ξ in E, kernel p ν f x ξ) =
      representative 1 (E.indicator (⇑f)) ∘ Φ p ν from funext (kernel_eq p ν f hE),
    ENNReal.ofReal_mul (by positivity),ofReal_norm,Lp.enorm_def]
  refine (pullback_two h hj _).trans (mul_le_mul_right ?_ _)
  rw [inverse_norm (integrable_cut f hE he) ((Lp.memLp f).indicator hE),
    eLpNorm_indicator_eq_eLpNorm_restrict hE]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

end Curvature.Initial.NarrowCap
