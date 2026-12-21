import Curvature.Initial.ForcedStrip.Volume

/-!
# From a uniform leaf bound to a bulk bound

For `st:initial-angular:lapse-multipliers`, the low bounds give only
essential suprema in time. Integrate the power with the actual lapse
and leaf area before taking the root, for both exponents two and four.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.LapseMultipliers
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times dV)
open Norms (timeMeasure timeLp leafLp stripLp mixedLp)
open Volume (extend leafIntegral)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (h : Datum T CL ε g k F) {A : ℝ≥0∞} {f : Ambient → ℝ} {n : ℕ}

private theorem power {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : X → ℝ} (hn : 0 < n) :
    eLpNorm v n μ ^ n = ∫⁻ x, ‖v x‖ₑ ^ n ∂μ := by
  simpa only [NNReal.coe_natCast,ENNReal.coe_natCast,ENNReal.rpow_natCast] using
    eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := μ) (p := (n : ℝ≥0)) (by positivity)

theorem ae_leaf (hm : mixedLp F g w ⊤ n f ≤ A) :
    ∀ᵐ s ∂timeMeasure, leafLp F g w s n f ≤ A := by
  unfold mixedLp timeLp at hm
  split_ifs at hm with _h
  · rw [eLpNorm_exponent_top] at hm
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun s => leafLp F g w s n f) timeMeasure]
      with s hs
    rw [enorm_eq_self] at hs
    exact hs.trans hm
  exact .of_forall fun _ => le_top.trans hm

include h in
theorem bulk (hs : CL*ε ≤ 1/2) (hn : 0 < n)
    (hf : ContinuousOn f (F.S w)) (hm : mixedLp F g w ⊤ n f ≤ A) :
    stripLp F g w n f ≤ 8*A := by
  let u : F.S w → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ n
  let v := extend F w u
  have hv : Measurable v := Volume.extend_measurable w
    (hf.restrict.measurable.enorm.pow_const n)
  have he (x : Ambient) (hx : x ∈ F.S w) : v x = ‖f x‖ₑ ^ n :=
    Volume.extend_mem F w u ⟨x,hx⟩
  apply (ENNReal.pow_le_pow_left_iff hn.ne').mp
  rw [stripLp,power hn,mul_pow]
  calc
    _ = ∫⁻ x in F.S w, v x ∂dV g :=
      lintegral_congr_ae ((ae_restrict_mem (Volume.closed w F).measurableSet).mono
        fun x hx => (he x hx).symm)
    _ = ∫⁻ s, leafIntegral F g w v s ∂timeMeasure := Volume.integrate h w hv
    _ ≤ ∫⁻ _s, 2 * A^n ∂timeMeasure := by
      refine lintegral_mono_ae ?_
      filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
        ae_leaf hm] with s hst ht
      refine le_trans ?_ (mul_le_mul_right (pow_le_pow_left₀ zero_le ht n) 2)
      change (∫⁻ x, ENNReal.ofReal (F.a g w x) * v x ∂(F.chartArea g w s).map
        (fun y => F.X w (s,y))) ≤ _
      rw [(Volume.chart_embedding w F hst).lintegral_map,leafLp,power hn,
        ← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono fun y => ?_
      have hx := F.mem w (z := (s,y)) ⟨hst,trivial⟩
      simp only [ he _ hx,Phase.pullScalar]
      have h₂ : F.a g w (F.X w (s,y)) ≤ 2 := by
        linarith [(abs_le.mp (Volume.lapse_bound h w _ hx)).2]
      exact mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal h₂) _
    _ = 8 * A^n := by
      rw [lintegral_const,timeMeasure,Measure.restrict_apply_univ,Real.volume_Icc]
      norm_num
      ring
    _ ≤ _ := mul_le_mul_left (le_self_pow₀ (by norm_num) hn.ne') _

end Curvature.Initial.ForcedStrip.LapseMultipliers
