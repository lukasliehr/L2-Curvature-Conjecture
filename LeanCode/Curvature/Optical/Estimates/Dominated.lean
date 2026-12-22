import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence of L² differences

Lemma 77.2 (`st:xb-112:dominated-l2`). Keep the chosen representatives
until after integration. The eventual bound is allowed a different
exceptional null set at each index.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Curvature.Optical

variable {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {l : Filter ι} [l.IsCountablyGenerated]

theorem dominated_l2 {u : ι → X → E} {v : X → E} {b : X → ℝ}
    (hu : ∀ i, MemLp (u i) 2 μ) (hv : MemLp v 2 μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) l (𝓝 (v x)))
    (hb : Integrable b μ) (h : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖u i x - v x‖ ^ 2 ≤ b x) :
    Tendsto (fun i => ‖(hu i).toLp (u i) - hv.toLp v‖) l (𝓝 0) := by
  let d (i : ι) (x : X) := ‖u i x - v x‖ ^ 2
  have hd : Tendsto (fun i => ∫ x, d i x ∂μ) l (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence b
      (.of_forall fun i => ((hu i).1.sub hv.1).norm.pow 2) ?_ hb ?_
    · exact h.mono fun _ hi => hi.mono fun _ hx =>
        (Real.norm_of_nonneg (sq_nonneg _)).trans_le hx
    · filter_upwards [ht] with x hx
      simpa only [d, sub_self, norm_zero, zero_pow two_ne_zero] using
        (hx.sub_const (v x)).norm.pow 2
  rw [integral_zero] at hd
  have hs := hd.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr fun i => ?_
  rw [← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm ((hu i).sub hv).1,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top ((hu i).sub hv).1]
  simp only [d, Pi.sub_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div]

/-- Class form with the representatives selected by `Lp`. -/
theorem dominated_l2_classes {u : ι → Lp E 2 μ} {v : Lp E 2 μ} {b : X → ℝ}
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) l (𝓝 (v x)))
    (hb : Integrable b μ) (h : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖u i x - v x‖ ^ 2 ≤ b x) :
    Tendsto (fun i => ‖u i - v‖) l (𝓝 0) := by
  simpa only [Lp.toLp_coeFn] using
    dominated_l2 (fun i => Lp.memLp (u i)) (Lp.memLp v) ht hb h

end Curvature.Optical
