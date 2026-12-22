import Curvature.FIO.Cubes.Comparison
import Curvature.FIO.CubeAverage.Basic

/-!
# Frequency support and spatial support estimates

For Lemma 26.5 (`fio:cubes`) the cut input has finite L¹ norm
with the square root of the cube volume. On the spatial side the
error has compact support, possibly of zero measure.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.FIO.Cubes

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
open CubeAverage (cube cut cut_ae cube_subset measurable_cube volume_cube)

theorem cut_vanish (L : ℝ) (z : X) (f : D) :
    ∀ᵐ ξ ∂volume, ξ ∉ cube L z → (cut L z f).val ξ = 0 := by
  filter_upwards [cut_ae L z f] with ξ he hh
  exact he.trans (indicator_of_notMem hh _)

theorem cut_L1 {L : ℝ} (hL : 0 ≤ L) (z : X) (f : D) :
    (∫ ξ, ‖(cut L z f).val ξ‖) ≤ √(L^3) * ‖(cut L z f).val‖ := by
  let V := cube L z
  let g := cut L z f
  have hm : MeasurableSet V := measurable_cube L z
  have hv : volume V < ⊤ := (measure_mono (cube_subset hL z)).trans_lt measure_closedBall_lt_top
  let u := V.indicator (fun _ => (1:ℝ))
  have hu : MemLp u 2 volume := memLp_indicator_const _ hm _ (.inr hv.ne)
  have he : (∫ ξ, u ξ ^ 2) = L ^ 3 := by
    have hh : (fun ξ => u ξ ^ 2) = u := by
      funext ξ
      by_cases h : ξ ∈ V <;> simp [u,h]
    rw [hh,integral_indicator_const _ hm,smul_eq_mul,mul_one]
    exact volume_cube hL z
  have hf : (fun ξ => ‖g.val ξ‖) =ᵐ[volume] fun ξ => u ξ * ‖g.val ξ‖ := by
    filter_upwards [cut_vanish L z f] with ξ h
    by_cases hz : ξ ∈ V
    · simp [u,hz]
    · simp [g,h hz]
  have hb := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume)
    (f := u) (g := fun ξ => ‖g.val ξ‖) Real.HolderConjugate.two_two
    (.of_forall fun ξ => indicator_nonneg (fun _ _ => zero_le_one) ξ)
    (.of_forall fun _ => norm_nonneg _) (by simpa using hu)
    (by simpa using (Lp.memLp g.val).norm)
  rw [integral_congr_ae hf]
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,he,
    energy_real (f := g.val) (g := g.val) .rfl,Real.sqrt_sq (norm_nonneg _)] using hb

theorem compact_L2 {K : Set X} (hk : IsCompact K) (f : Scalar) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂volume, (x ∉ K → f x = 0) ∧ ‖f x‖ ≤ c) :
    ‖f‖ ≤ √(volume.real K) * c := by
  apply le_of_sq_le_sq _ (by positivity)
  have hi : Integrable (K.indicator fun _ => c ^ 2) volume :=
    (integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet
  rw [mul_pow,Real.sq_sqrt measureReal_nonneg,← energy_real (f := f) (g := f) .rfl]
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi ?_) ?_
  · filter_upwards [h] with x hx
    by_cases hK : x ∈ K
    · rw [indicator_of_mem hK]
      exact pow_le_pow_left₀ (norm_nonneg _) hx.2 _
    · simp [indicator_of_notMem hK,hx.1 hK]
  · rw [integral_indicator_const _ hk.measurableSet,smul_eq_mul]

theorem phase_diff {Φ Ψ : X → X → ℝ} (hΦ : Measurable (Function.uncurry Φ))
    (hΨ : Measurable (Function.uncurry Ψ)) (f : D) (x : X) {c : ℝ}
    (h : ∀ᵐ ξ ∂volume, f.val ξ ≠ 0 → |Φ x ξ - Ψ x ξ| ≤ c) :
    ‖phase Φ f x - phase Ψ f x‖ ≤ |normalization| * (c * ∫ ξ, ‖f.val ξ‖) := by
  rw [phase,phase,← smul_sub,norm_smul,Real.norm_eq_abs,
    ← integral_sub (phase_integrable hΦ f x) (phase_integrable hΨ f x)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((Initial.Bounds.integrable f).norm.const_mul c) ?_
  filter_upwards [h] with ξ hξ
  by_cases hz : f.val ξ = 0
  · simp [hz]
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right ((Initial.PhaseExponential.bound _ _).trans (hξ hz))
    (norm_nonneg _)

end Curvature.FIO.Cubes
