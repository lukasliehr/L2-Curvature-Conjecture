import Curvature.Optical.Buffer.Connection
import Curvature.Optical.Buffer.Distance
import Curvature.Optical.PhaseSlab.Faces

/-!
# Localized connection traces

For `st:fd093-1:connection`. The transverse trace inequality is applied to 𝒜 and to
`χ_{r,r+1}𝒜₀`. The constant depends only on `r`, `Λ`, `A`, the frame constant C and the cutoff
profile, and it is chosen before the buffer, the level and the angle.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (sliceVolume sectionArea face)

theorem norm_two {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] (f : α → V)
    (μ : Measure α) : eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) :=
  (eLpNorm_enorm f).symm.trans (power_two μ fun x => ‖f x‖ₑ).symm

/-- The slope of the cutoff `χ_{r,r+1}` in a slice metric. -/
def cutoffSlope (r Λ : ℝ) : ℝ := √Λ * (6*(r+1)*bound 1/((r+1)^2-r^2))

variable {S Λ A r : ℝ} {hS : 0 < S} (B : BufferSlab S Λ) {t : ℝ} {ι : Type*} [Fintype ι]
    {f : ι → ℝ × Space → ℝ}

omit [Fintype ι] in
theorem cutoffSlope_nonneg (hr : 0 < r) : 0 ≤ cutoffSlope r Λ :=
  mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (mul_nonneg (by linarith) (bound_nonneg 1))
    (gap_pos hr (lt_add_one r)).le)

theorem cutoff_derivative (hr : 0 < r) (x w : Space) :
    |fderiv ℝ (cutoff r (r+1)) x w| ≤ 6*(r+1)*bound 1/((r+1)^2-r^2) * ‖w‖ := by
  have hp := gap_pos hr (lt_add_one r)
  have hb := bound_nonneg 1
  by_cases hx : ‖x‖ ≤ r+1
  · rw [cutoff_fderiv,abs_mul,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have h1 : |⟪x,w⟫| ≤ (r+1) * ‖w‖ :=
      (abs_real_inner_le_norm x w).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg w))
    calc _ ≤ bound 1 * (6 * ((r+1) * ‖w‖) / ((r+1)^2-r^2)) :=
          mul_le_mul (deriv_le _) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by norm_num)) hp.le) (by positivity) hb
      _ = _ := by ring
  · have h1 : x ∉ tsupport (cutoff r (r+1)) := fun h =>
      hx (mem_closedBall_zero_iff.mp (cutoff_support hr (lt_add_one r) h))
    rw [fderiv_of_notMem_tsupport ℝ h1,zero_apply,abs_zero]
    have : 0 ≤ r+1 := by linarith
    positivity

theorem cutoff_slice (ht : t ∈ Icc 0 S) (hr : 0 < r) (x w : Space) :
    |fderiv ℝ (cutoff r (r+1)) x w| ≤ √(B.slab.slice (t,x) w w) * cutoffSlope r Λ := by
  have hp := gap_pos hr (lt_add_one r)
  have hc : 0 ≤ 6*(r+1)*bound 1/((r+1)^2-r^2) :=
    div_nonneg (mul_nonneg (by linarith) (bound_nonneg 1)) hp.le
  refine (cutoff_derivative hr x w).trans ?_
  refine (mul_le_mul_of_nonneg_left (B.norm_le_length ht x w) hc).trans_eq ?_
  change _ * (√Λ * √(B.slab.slice (t,x) w w)) = _
  rw [cutoffSlope]
  ring

theorem size_enorm (x : Space) : ‖SliceFrame.size f (t,x)‖ₑ = ‖arrayAt f t x‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,arrayAt_norm,
    Real.norm_of_nonneg (show 0 ≤ SliceFrame.size f (t,x) from Real.sqrt_nonneg _)]

theorem size_norm (p : ℝ≥0∞) (μ : Measure Space) :
    eLpNorm (fun x => SliceFrame.size f (t,x)) p μ = eLpNorm (arrayAt f t) p μ :=
  eLpNorm_congr_enorm_ae (.of_forall fun x => size_enorm x)

variable {B} (h : B.Charts A)
    (hf : ∀ i, SmoothFunction (Time.Domain.closedInterval hS) Space (f i)) (ht : t ∈ Icc 0 S)
    {N : ℝ≥0∞} (hN : N ≠ ⊤) (θ : Sphere) (v : ℝ)
include h hf ht hN

/-- The section trace of an array with `L²` bounds for the array and its derivative. -/
theorem array_section (h2 : eLpNorm (fun x => SliceFrame.size f (t,x)) 2 (sliceVolume B.slab t) ≤ N)
    (hd : eLpNorm (fun x => SliceFrame.dsize B.slab f (t,x)) 2 (sliceVolume B.slab t) ≤ N) :
    eLpNorm (fun x => SliceFrame.size f (t,x)) 2 (sectionArea B.phase t v θ) ≤
      ENNReal.ofReal (2*A^3) * N := by
  rw [size_norm] at h2 ⊢
  rw [norm_two]
  exact trace_root (zero_le_one.trans h.one_le) (h.slice_trace ht (θ := θ)
    ((arrayAt_contDiff hf ht).of_le (by simp)) (dsize_continuous B hf ht).measurable
    (arrayAt_fderiv B hf ht) (fun _ => Real.sqrt_nonneg _) (h2.trans_lt hN.lt_top) v) h2 hd

/-- The section trace in a ball of an array with an `L⁴` bound and an `L²` bound for its
derivative. -/
theorem array_ball (hr : 0 < r)
    (h4 : eLpNorm (fun x => SliceFrame.size f (t,x)) 4 (sliceVolume B.slab t) ≤ N)
    (hd : eLpNorm (fun x => SliceFrame.dsize B.slab f (t,x)) 2 (sliceVolume B.slab t) ≤ N) :
    eLpNorm (fun x => SliceFrame.size f (t,x)) 2
        ((sectionArea B.phase t v θ).restrict (Metric.closedBall 0 r)) ≤
      ENNReal.ofReal (2*A^3) * (N * (1 + (1 + ENNReal.ofReal (cutoffSlope r Λ)) *
        ENNReal.ofReal (8*Λ^(3/2:ℝ)*(r+1)^3) ^ (1/4:ℝ))) := by
  set μ := sliceVolume B.slab t with hμ
  set q := ENNReal.ofReal (8*Λ^(3/2:ℝ)*(r+1)^3) ^ (1/4:ℝ) with hq
  set β := cutoffSlope r Λ with hβ
  let ξ := cutoff r (r+1)
  let U : Set Space := Metric.closedBall 0 (r+1)
  let a := arrayAt f t
  let s : Space → ℝ := fun x => SliceFrame.size f (t,x)
  let u : Space → EuclideanSpace ℝ ι := fun x => ξ x • a x
  let D : Space → ℝ := fun x => SliceFrame.dsize B.slab f (t,x) + β * U.indicator s x
  have hξ : ContDiff ℝ ∞ ξ := cutoff_smooth r (r+1)
  have ha : ContDiff ℝ ∞ a := arrayAt_contDiff hf ht
  have hU : MeasurableSet U := Metric.isClosed_closedBall.measurableSet
  have hs : Continuous s := by
    refine (ha.continuous.norm).congr fun x => arrayAt_norm x
  have hs0 : ∀ x, 0 ≤ s x := fun x => Real.sqrt_nonneg _
  have hβ0 : 0 ≤ β := cutoffSlope_nonneg hr
  have hm := (hs.measurable.indicator hU).aestronglyMeasurable (μ := μ)
  -- Hölder on the ball
  have h1 : eLpNorm (U.indicator s) 2 μ ≤ N * q := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hU]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 4) (by norm_num)
      hs.aestronglyMeasurable).trans ?_
    refine mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans h4) ?_
    rw [Measure.restrict_apply_univ]
    have he : 1/(2:ℝ≥0∞).toReal - 1/(4:ℝ≥0∞).toReal = 1/4 := by norm_num
    rw [he]
    exact ENNReal.rpow_le_rpow (B.volume_ball_le ht (by linarith)) (by norm_num)
  have h2 : eLpNorm u 2 μ ≤ N * q := by
    refine (eLpNorm_mono fun x => ?_).trans h1
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx,norm_smul,Real.norm_of_nonneg (hs0 x)]
      refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans_eq
        ((one_mul _).trans (arrayAt_norm x))
      rw [Real.norm_of_nonneg (cutoff_mem r (r+1) x).1]
      exact (cutoff_mem r (r+1) x).2
    · have h0 : ξ x = 0 := cutoff_zero hr (lt_add_one r)
        (not_le.mp fun h => hx (mem_closedBall_zero_iff.mpr h)).le
      rw [indicator_of_notMem hx]
      change ‖ξ x • a x‖ ≤ _
      rw [h0,zero_smul,norm_zero,norm_zero]
  have h3 : eLpNorm D 2 μ ≤ N + ENNReal.ofReal β * (N * q) := by
    refine (eLpNorm_add_le (dsize_continuous B hf ht).aestronglyMeasurable (hm.const_mul β)
      (by norm_num)).trans (add_le_add hd ?_)
    refine (eLpNorm_const_smul_le (c := β) (f := U.indicator s)).trans ?_
    rw [Real.enorm_of_nonneg hβ0]
    exact mul_le_mul_right h1 _
  have h5 : ∀ x w, ‖fderiv ℝ u x w‖ ≤ √(B.slab.slice (t,x) w w) * D x := fun x w => by
    have hd1 := ((hξ.differentiable (by simp) x).hasFDerivAt.smul
      (ha.differentiable (by simp) x).hasFDerivAt).fderiv
    have he : fderiv ℝ u x w = ξ x • fderiv ℝ a x w + (fderiv ℝ ξ x w) • a x :=
      DFunLike.congr_fun hd1 w
    have hg : 0 ≤ √(B.slab.slice (t,x) w w) := Real.sqrt_nonneg _
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,mul_add]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans ((one_mul _).trans_le
        (arrayAt_fderiv B hf ht x w))
      rw [Real.norm_of_nonneg (cutoff_mem r (r+1) x).1]
      exact (cutoff_mem r (r+1) x).2
    · by_cases hx : x ∈ U
      · rw [indicator_of_mem hx,← mul_assoc]
        exact mul_le_mul (cutoff_slice B ht hr x w) (arrayAt_norm x).le (norm_nonneg _)
          (mul_nonneg hg hβ0)
      · have h0 : fderiv ℝ ξ x = 0 := fderiv_of_notMem_tsupport ℝ fun h =>
          hx (cutoff_support hr (lt_add_one r) h)
        rw [indicator_of_notMem hx,h0,zero_apply,norm_zero,zero_mul,mul_zero,mul_zero]
  have h6 : ∀ x, 0 ≤ D x := fun x => add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg hβ0 (indicator_nonneg (fun x _ => hs0 x) x))
  have hq0 : q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have h7 := h.slice_trace ht (θ := θ) ((hξ.smul ha).of_le (by simp))
    ((dsize_continuous B hf ht).measurable.add ((hs.measurable.indicator hU).const_mul β)) h5 h6
    (h2.trans_lt (ENNReal.mul_lt_top hN.lt_top hq0.lt_top)) v
  have h8 : eLpNorm s 2 ((sectionArea B.phase t v θ).restrict (Metric.closedBall 0 r)) ≤
      eLpNorm u 2 (sectionArea B.phase t v θ) := by
    refine le_trans ?_ (eLpNorm_mono_measure u
      (Measure.restrict_le_self (s := Metric.closedBall (0:Space) r)))
    refine (eLpNorm_congr_enorm_ae ?_).le
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
    refine (size_enorm x).trans ?_
    change _ = ‖ξ x • a x‖ₑ
    rw [show ξ x = 1 from cutoff_one hr (lt_add_one r) hx,one_smul]
  refine h8.trans ?_
  rw [norm_two]
  refine trace_root (zero_le_one.trans h.one_le) h7 (h2.trans ?_) (h3.trans ?_)
  · rw [mul_add,mul_one,add_mul,mul_add,one_mul]
    exact le_add_left le_self_add
  · refine le_of_eq_of_le ?_ (mul_le_mul_right (add_le_add_right (mul_le_mul_left
      (le_add_self : ENNReal.ofReal β ≤ 1 + ENNReal.ofReal β) q) 1) N)
    ring

end Curvature.Optical.Buffer
