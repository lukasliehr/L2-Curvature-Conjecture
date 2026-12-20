import Curvature.Sobolev.HomogeneousConvolution.Dyadic
import Curvature.Sobolev.LocalTools
import Curvature.Extension.Radial.Young
import Curvature.Extension.Radial.LocalIntegral

/-!
# Physical convergence for bounded-support L² data

On any compact output set the kernel may be truncated to a single ball.
The almost everywhere support condition on the data suffices, since
translation followed by reflection preserves null sets.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal Real Topology ContDiff

namespace Curvature.Extension.Radial.Dyadic

open Sobolev

variable {K f : X → ℂ} {d : ℕ}

theorem trunc_local_L1 (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)
    {B : Set X} (hb : MeasurableSet B) (hB : IntegrableOn K B) :
    Tendsto (fun N ↦ eLpNorm (B.indicator (trunc K N) - B.indicator K) 1 volume)
      atTop (𝓝 0) := by
  let μ : Measure X := volume.restrict B
  have hm (n) : Integrable (trunc K n - K) μ :=
    ((trunc_integrable hc n).integrableOn).sub hB
  have hh : (∫⁻ x, ‖K x‖ₑ + ‖K x‖ₑ ∂μ) ≠ ⊤ := by
    rw [lintegral_add_left' hB.aestronglyMeasurable.enorm]
    exact (ENNReal.add_lt_top.mpr ⟨hB.hasFiniteIntegral,hB.hasFiniteIntegral⟩).ne
  have he := tendsto_lintegral_of_dominated_convergence' (μ := μ)
    (F := fun n x ↦ ‖(trunc K n - K) x‖ₑ) (f := fun _ ↦ 0) _
    (fun n ↦ (hm n).aestronglyMeasurable.enorm)
    (fun n ↦ Eventually.of_forall fun x ↦ enorm_sub_le.trans
      (add_le_add_left (enorm_le_iff_norm_le.mpr (packet_bound K _ _ x)) _))
    hh (Eventually.of_forall fun x ↦ EventuallyEq.tendsto ((trunc_eventually h0 x).mono
      fun n hn ↦ by dsimp only at hn ⊢; rw [Pi.sub_apply, hn, sub_self, enorm_zero]))
  rw [lintegral_zero] at he
  simp_rw [← indicator_sub', eLpNorm_indicator_eq_eLpNorm_restrict hb,
    eLpNorm_one_eq_lintegral_enorm]
  exact he

theorem bounded_input_integrable (hf : MemLp f 2) {L : ℝ} (hL : ∀ᵐ x, L ≤ ‖x‖ → f x = 0) :
    Integrable f := by
  have h : (ball 0 L).indicator f =ᵐ[volume] f := by
    filter_upwards [hL] with x hx
    by_cases h : x ∈ ball (0 : X) L
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hx (by simpa [mem_ball] using h)]
  haveI : IsFiniteMeasure (volume.restrict (ball (0 : X) L)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi : IntegrableOn f (ball 0 L) := (hf.restrict _).integrable (by norm_num)
  exact (hi.integrable_indicator measurableSet_ball).congr h

theorem convolve_restrict_integrand (K : X → ℂ) {L A : ℝ} (hL : ∀ᵐ x, L ≤ ‖x‖ → f x = 0)
    {x : X} (hx : x ∈ ball 0 A) :
    (fun z ↦ (ball 0 (A + L)).indicator K z * f (x-z)) =ᵐ[volume]
      (fun z ↦ K z * f (x-z)) := by
  have hx' : ‖x‖ < A := by simpa [mem_ball] using hx
  filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hL] with z hz
  by_cases h : z ∈ ball (0 : X) (A + L)
  · rw [indicator_of_mem h]
  · have he : A + L ≤ ‖z‖ := by simpa [mem_ball] using h
    have hu : L ≤ ‖x - z‖ := by
      have hh := norm_sub_norm_le z x
      rw [norm_sub_rev] at hh
      linarith
    rw [hz hu, mul_zero, mul_zero]

theorem convolve_restrict_ball (K : X → ℂ) {L A : ℝ} (hL : ∀ᵐ x, L ≤ ‖x‖ → f x = 0)
    {x : X} (hx : x ∈ ball 0 A) :
    convolve ((ball 0 (A + L)).indicator K) f x = convolve K f x :=
  integral_congr_ae (convolve_restrict_integrand K hL hx)

/-- The defining integral is absolutely convergent at almost every output point. -/
theorem convolve_ae_integrable (hK : ∀ A, IntegrableOn K (ball 0 A))
    (hf : MemLp f 2) {L : ℝ} (hL : ∀ᵐ x, L ≤ ‖x‖ → f x = 0) :
    ∀ᵐ x, Integrable fun z ↦ K z * f (x-z) := by
  have hh (n : ℕ) := (young_two
    ((hK (n + L)).integrable_indicator measurableSet_ball) hf).1
  filter_upwards [ae_all_iff.mpr hh] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact (hx n).congr (convolve_restrict_integrand K hL (mem_ball_zero_iff.mpr hn))

theorem convolve_sub_bound {H : X → ℂ} (hH : Integrable H) (hK : Integrable K)
    (hf : MemLp f 2) :
    eLpNorm (convolve H f - convolve K f) 2 volume ≤
      eLpNorm (H - K) 1 volume * eLpNorm f 2 volume := by
  have he : convolve H f - convolve K f =ᵐ[volume] convolve (H - K) f := by
    filter_upwards [(young_two hH hf).1, (young_two hK hf).1] with x hx hx'
    rw [Pi.sub_apply, convolve, convolve, convolve, ← integral_sub hx hx']
    simp only [Pi.sub_apply, sub_mul]
  rw [eLpNorm_congr_ae he]
  exact (young_two (hH.sub hK) hf).2.2

/-- The convergence argument also applies to the first derivative kernels. -/
theorem local_convolution_of_L1_tendsto {H : ℕ → X → ℂ}
    (hiK : ∀ r : ℝ, IntegrableOn K (ball 0 r)) (hH : ∀ n, Integrable (H n))
    (htK : ∀ r : ℝ, Tendsto (fun n ↦ eLpNorm
      ((ball 0 r).indicator (H n) - (ball 0 r).indicator K) 1 volume) atTop (𝓝 0))
    (hf : MemLp f 2) {L : ℝ} (hL : ∀ᵐ x, L ≤ ‖x‖ → f x = 0) :
    TendstoLocalL2 ⊤ (fun N ↦ convolve (H N) f) atTop (convolve K f) := by
  intro S _ hs
  obtain ⟨A,hA⟩ := hs.isBounded.subset_ball 0
  let B := ball (0 : X) (A + L)
  have hi : IntegrableOn K B := hiK _
  have hb : Integrable (B.indicator K) := hi.integrable_indicator measurableSet_ball
  have he (H : X → ℂ) : convolve (B.indicator H) f =ᵐ[volume.restrict S] convolve H f :=
    (ae_restrict_mem hs.measurableSet).mono fun _ hx ↦ convolve_restrict_ball H hL (hA hx)
  refine ⟨((young_two hb hf).2.1.restrict _).ae_eq (he K), ?_⟩
  have ht := ENNReal.Tendsto.mul_const (b := eLpNorm f 2 volume)
    (htK (A + L)) (Or.inr hf.2.ne)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le) ?_
  intro n
  dsimp only
  rw [← eLpNorm_congr_ae ((he (H n)).sub (he K))]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (convolve_sub_bound ((hH n).indicator measurableSet_ball) hb hf)

theorem local_convolution (hd : d = 1 ∨ d = 2) (hK : Homogeneous ((d : ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) (hf : MemLp f 2)
    {L : ℝ} (hL : ∀ᵐ x, L ≤ ‖x‖ → f x = 0) :
    TendstoLocalL2 ⊤ (fun N ↦ convolve (trunc K N) f) atTop (convolve K f) := by
  have hi := homogeneous_integrableOn_ball hd hK h0 hc
  exact local_convolution_of_L1_tendsto hi (trunc_integrable hc)
    (fun r ↦ trunc_local_L1 h0 hc measurableSet_ball (hi r)) hf hL

end Curvature.Extension.Radial.Dyadic
