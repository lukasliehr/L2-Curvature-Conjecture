import Curvature.Initial.ForcedStrip.LapseMultipliers.Bulk
import Curvature.Initial.ForcedStrip.VectorTrace.Bulk.Basic

/-!
# Products integrated over the graph strip

For `st:initial-angular:vector-trace-prop`, use the volume identity
in the direction that bounds bulk energy by the time integral of
leaf energy. The bound on a coefficient may hold only almost
everywhere in time, as in (L2).
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Bulk
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times dV)
open Norms (timeMeasure timeLp leafLp stripLp mixedLp)
open Volume (extend leafIntegral)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {A : ℝ≥0∞} {f z : Ambient → ℝ}

private theorem square_eq {X Y : Type*} [MeasurableSpace X] [ENorm Y]
    (v : X → Y) (μ : Measure X) :
    eLpNorm v 2 μ ^ 2 = ∫⁻ x, ‖v x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := μ) (p := 2) two_ne_zero

include H

theorem strip_of_leaf (hs : CL*ε ≤ 1/2) (hf : ContinuousOn f (F.S w)) (hA : A < ⊤)
    {v : ℝ → ℝ≥0∞} (hm : ∀ᵐ s ∂timeMeasure, leafLp F g w s 2 f ≤ A * v s) :
    stripLp F g w 2 f ≤ 2 * A * timeLp 2 v := by
  let u : F.S w → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ 2
  let U := extend F w u
  have hv : Measurable U := Volume.extend_measurable w
    (hf.restrict.measurable.enorm.pow_const 2)
  have he (x : Ambient) (hx : x ∈ F.S w) : U x = ‖f x‖ₑ ^ 2 :=
    Volume.extend_mem F w u ⟨x,hx⟩
  have hu : eLpNorm v 2 timeMeasure ≤ timeLp 2 v := by
    unfold timeLp
    split_ifs
    · exact le_rfl
    exact le_top
  refine le_trans ?_ (mul_le_mul_right hu _)
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [stripLp,square_eq,mul_pow,square_eq,← lintegral_const_mul' _ _ (by finiteness)]
  calc
    _ = ∫⁻ x in F.S w, U x ∂dV g :=
      lintegral_congr_ae ((ae_restrict_mem (Volume.closed w F).measurableSet).mono
        fun x hx => (he x hx).symm)
    _ = ∫⁻ s, leafIntegral F g w U s ∂timeMeasure := Volume.integrate H w hv
    _ ≤ _ := by
      refine lintegral_mono_ae ?_
      filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
        hm] with s hst ht
      rw [enorm_eq_self,mul_pow,mul_assoc,← mul_pow]
      refine le_trans (b := 2 * leafLp F g w s 2 f ^ 2) ?_
        (mul_le_mul' (by norm_num) (pow_le_pow_left₀ zero_le ht _))
      change (∫⁻ x, ENNReal.ofReal (F.a g w x) * U x ∂(F.chartArea g w s).map
        (fun y => F.X w (s,y))) ≤ _
      rw [(Volume.chart_embedding w F hst).lintegral_map,leafLp,square_eq,
        ← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_mono fun y => ?_
      have hx := F.mem w (z := (s,y)) ⟨hst,trivial⟩
      simp only [he _ hx,Phase.pullScalar]
      have h₂ : F.a g w (F.X w (s,y)) ≤ 2 := by
        linarith [(abs_le.mp (Volume.lapse_bound H w _ hx)).2]
      exact mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal h₂) _

omit H in
theorem pull_measurable (hf : ContinuousOn f (F.S w)) {s : ℝ} (hs : s ∈ times 2) :
    AEStronglyMeasurable (F.pullScalar w f s) (F.chartArea g w s) :=
  (hf.comp_continuous (F.chart w hs).1.continuous
    (fun _ => F.mem w ⟨hs,trivial⟩)).aestronglyMeasurable

theorem strip_product (hs : CL*ε ≤ 1/2) (hf : ContinuousOn f (F.S w)) (hz : ContinuousOn z (F.S w))
    (hA : A < ⊤) (hm : ∀ᵐ s ∂timeMeasure, leafLp F g w s 4 f ≤ A) :
    stripLp F g w 2 (f * z) ≤ 2 * A * mixedLp F g w 2 4 z := by
  refine strip_of_leaf H hs (hf.mul hz) hA ?_
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc,
    hm] with s hst ht
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  exact (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
    (pull_measurable hz hst) (pull_measurable hf hst)).trans (mul_le_mul_left ht _)

end Curvature.Initial.ForcedStrip.VectorTrace.Bulk
