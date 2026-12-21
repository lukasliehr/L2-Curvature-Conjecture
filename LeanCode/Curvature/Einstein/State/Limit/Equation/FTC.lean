import Curvature.Einstein.State.Primitive
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Passing an evolution identity through uniform convergence

On the entire closed time interval, first integrate the given
within-derivatives. Uniform convergence controls the oriented
integrals on both sides of the base time; differentiation of the
limiting primitive recovers the endpoint derivatives as well.

See `st:fd029-3:iteration-limit`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration.Limit

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {T : ℝ} {u f : ℕ → ℝ → W} {v g : ℝ → W}

local notation "I" => Icc (-T) T

private theorem increment (hT : 0 < T) (hg : ContinuousOn g I)
    (hd : ∀ t ∈ I, HasDerivWithinAt v (g t) I t) {s : ℝ} (hs : s ∈ I) :
    v s = v 0 + ∫ t in (0:ℝ)..s, g t := by
  let F := fun r => v r - ∫ t in (0:ℝ)..r, g t
  have hD (t) (ht : t ∈ I) : HasDerivWithinAt F 0 I t := by
    simpa only [sub_self] using! (hd t ht).sub (integral_derivative hg ht)
  have he (t) (ht : t ∈ I) : fderivWithin ℝ F I t = 0 := by
    rw [(hD t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc (by linarith : -T < T) _ ht)]
    simp
  have hh := (convex_Icc (-T) T).is_const_of_fderivWithin_eq_zero (f := F)
    (fun t ht => (hD t ht).differentiableWithinAt) he hs
    (show (0:ℝ) ∈ I from ⟨neg_nonpos.mpr hT.le,hT.le⟩)
  simpa only [F,intervalIntegral.integral_same,sub_zero,sub_eq_iff_eq_add] using hh

omit [CompleteSpace W] in
theorem integral_limit (hf : ∀ n, ContinuousOn (f n) I)
    (hc : TendstoUniformlyOn f g atTop I) {s : ℝ} (hs : s ∈ I) :
    Tendsto (fun n => ∫ t in (0:ℝ)..s, f n t) atTop (𝓝 (∫ t in (0:ℝ)..s, g t)) := by
  have hg := hc.continuousOn (Eventually.of_forall hf).frequently
  have h0 : (0:ℝ) ∈ I := by constructor <;> linarith [hs.1,hs.2]
  have hi := uIcc_subset_Icc h0 hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (|s-0|+1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc δ hd] with n hn
  rw [dist_comm,dist_eq_norm,← intervalIntegral.integral_sub
    (hg.mono hi).intervalIntegrable ((hf n).mono hi).intervalIntegrable]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) ?_).trans_lt ?_
  · intro t ht
    rw [← dist_eq_norm]
    exact (hn t (hi (uIoc_subset_uIcc ht))).le
  · exact (mul_lt_mul_of_pos_left (lt_add_one _) hd).trans_eq
      (div_mul_cancel₀ ε (by positivity))

theorem evolution_limit (hT : 0 < T) (hf : ∀ n, ContinuousOn (f n) I)
    (hd : ∀ n t, t ∈ I → HasDerivWithinAt (u n) (f n t) I t)
    (hu : ∀ t ∈ I, Tendsto (fun n => u n t) atTop (𝓝 (v t)))
    (hc : TendstoUniformlyOn f g atTop I) {s : ℝ} (hs : s ∈ I) :
    HasDerivWithinAt v (g s) I s := by
  have hg := hc.continuousOn (Eventually.of_forall hf).frequently
  have he (r) (hr : r ∈ I) : v r = v 0 + ∫ t in (0:ℝ)..r, g t := by
    have H := (hu 0 ⟨neg_nonpos.mpr hT.le,hT.le⟩).add (integral_limit hf hc hr)
    exact tendsto_nhds_unique (hu r hr)
      (H.congr' (.of_forall fun n => (increment hT (hf n) (hd n) hr).symm))
  exact ((integral_derivative hg hs).const_add (v 0)).congr_of_mem he hs

end Curvature.Einstein.Iteration.Limit
