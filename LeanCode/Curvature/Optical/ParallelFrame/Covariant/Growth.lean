import Curvature.Optical.ParallelFrame.Covariant.Remainder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Growth of the rotation and frame derivative on one ray

For `st:fd096-1:frame-covariant` only the integrated null form
needs to be bounded on every ray. The torsion lengths can grow
at individual labels, and are kept in the pointwise estimate.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical

open Sharp (X time slab xt)
open Sobolev (axis)

namespace ParallelFrame

def growth (Λ : ℝ) := 4 * (√Λ * (√Λ * (5+6*Λ)))

theorem growth_pos {Λ : ℝ} (h : 1 ≤ Λ) : 0 < growth Λ := by
  unfold growth
  positivity

end ParallelFrame

namespace BroadFace

open ParallelFrame (growth)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {t : ℝ}

theorem continuous_K : ContinuousOn (H.length H.K) (ClosedData.cylinder 0 s X) :=
  H.evolution.size_continuous (K := H.K) H.sectionData.smooth.continuousOn
    (fun _ hz => H.A_apply hz)

theorem corrected_increment (hR : H.RotationLaw) (ht : t ∈ Icc 0 s) (y : X) (k : Fin 2)
    {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ r ∈ Icc 0 s, H.length H.zeta (r,y) + H.length H.kappaBar (r,y) ≤ b) :
    |H.corrected (t,y) (axis k) - H.corrected (0,y) (axis k)| ≤ 6*√Λ*b * Λ := by
  let F (r : ℝ) := H.corrected (r,y) (axis k)
  let V (r : ℝ) := H.term (r,y) (axis k) 0 1 - H.term (r,y) (axis k) 1 0
  let K (r : ℝ) := H.length H.K (r,y)
  have hc : ContinuousOn K (Icc 0 s) := ParallelFrame.on_ray H.continuous_K y
  have hs : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
  have hf : ContinuousOn F (Icc 0 s) :=
    fun r hr => (H.corrected_derivative hR hr y _).continuousWithinAt
  have hd (r) (hr : r ∈ Ioo 0 t) : HasDerivAt F (V r) r := by
    have hh := Ioo_subset_Ioo_right ht.2 hr
    exact (H.corrected_derivative hR (Ioo_subset_Icc_self hh) y _).hasDerivAt
      (Icc_mem_nhds hh.1 hh.2)
  have hh : ‖F t - F 0‖ ≤ ∫ r in (0:ℝ)..t, 6*√Λ*b * K r := by
    refine norm_sub_le_integral_of_norm_deriv_le_of_le ht.1 (hf.mono hs)
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (.of_forall fun r hr => ?_) (((hc.const_mul _).mono hs).intervalIntegrable_of_Icc ht.1)
    have hr' := hs (Ioo_subset_Icc_self hr)
    rw [(hd r hr).deriv,Real.norm_eq_abs]
    exact (H.rate_bound (z := (r,y)) (ClosedData.mem hr') k).trans
      ((mul_le_mul_of_nonneg_left (hu r hr') (mul_nonneg (by positivity)
        (H.length_nonneg _ _))).trans_eq (mul_right_comm _ _ _))
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le ht.1] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hi : (∫ r in Ioc (0:ℝ) t, K r) ≤ H.kStar y :=
    setIntegral_mono_set hc.integrableOn_Icc (.of_forall fun _ => H.length_nonneg _ _)
      (.of_forall fun _ hr => hs (Ioc_subset_Icc_self hr))
  exact hi.trans ((H.kStar_le y).trans
    (mul_le_of_le_one_right (zero_le_one.trans H.one_le) H.ray_size.2))

theorem growth_bound (hR : H.RotationLaw) (ht : t ∈ Icc 0 s) (y : X)
    {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ r ∈ Icc 0 s, H.length H.zeta (r,y) + H.length H.kappaBar (r,y) ≤ b) :
    H.frameDerivative (t,y) ≤ growth Λ * (H.frameDerivative (0,y) + b) := by
  have hΛ := H.one_le
  have hd : 0 ≤ H.frameDerivative (0,y) := Real.sqrt_nonneg _
  have hz : (t,y) ∈ ClosedData.cylinder 0 s X := ClosedData.mem ht
  have h₀ := H.initial y
  have hh (r) (hr : r ∈ Icc 0 s) (k : Fin 2) :
      |H.twist H.zeta (r,y) (axis k)| ≤ 2*√Λ*b :=
    (H.twist_le (z := (r,y)) (ClosedData.mem hr) H.zeta k).trans
      (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (H.length_nonneg H.kappaBar _)).trans (hu r hr)) (by positivity))
  unfold growth
  rw [mul_assoc,mul_assoc,mul_assoc]
  apply H.derivative_le hz (by positivity)
  intro k
  have h₁ := H.corrected_increment hR ht y k hb hu
  unfold corrected at h₁
  have h₂ := H.rotation_axis h₀ k
  have h₃ := hh t ht k
  have h₄ := hh 0 h₀.1 k
  have he : 0 ≤ √Λ * H.frameDerivative (0,y) := by positivity
  have he' : 0 ≤ √Λ * b := by positivity
  have he'' : 0 ≤ √Λ * Λ * H.frameDerivative (0,y) := by positivity
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,
      (abs_le.mp h₃).1,(abs_le.mp h₄).2,he,he',he''],
    by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2,
      (abs_le.mp h₃).2,(abs_le.mp h₄).1,he,he',he'']⟩

end BroadFace
end Curvature.Optical
