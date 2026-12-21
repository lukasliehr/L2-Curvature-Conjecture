import Curvature.Initial.ForcedStrip.FirstNormal.Derivative.Trace
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.First
import Curvature.Initial.ForcedStrip.FirstNormal.Gradient

/-!
# Integrating the first derivative identity

Lemma 49.22 (`st:initial-angular:W-bounds`). One product estimate
applies to the second norm on a leaf and the fourth norm on the
strip. The low fields carry the factor ε in the term with W.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripLp stripSup magnitude)
open Low (vectorSize)
open VectorTrace (magnitude_continuous)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Derivative

def factor (CL : ℝ) := 100 * CL^2

def singleCost (CL : ℝ) := 48 * factor CL

theorem singleCost_pos {CL : ℝ} (hc : 1 ≤ CL) : 0 < singleCost CL := by
  have ha := zero_lt_one.trans_le hc
  unfold singleCost factor
  positivity

theorem factor_bounds {CL : ℝ} (hc : 1 ≤ CL) :
    72 * ENNReal.ofReal CL ≤ ENNReal.ofReal (factor CL) ∧
    8 * ENNReal.ofReal CL ^ 2 ≤ ENNReal.ofReal (factor CL) ∧
    ENNReal.ofReal (gradientCost CL) ≤ ENNReal.ofReal (factor CL) ∧
    8 * ENNReal.ofReal CL ≤ ENNReal.ofReal (factor CL) ∧
    ENNReal.ofReal CL ≤ ENNReal.ofReal (factor CL) := by
  have hp := zero_le_one.trans hc
  have h : CL ≤ CL^2 := le_self_pow₀ hc (by decide)
  rw [← ENNReal.ofReal_ofNat (n := 72),← ENNReal.ofReal_ofNat (n := 8),
    ← ENNReal.ofReal_pow hp,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 72),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8)]
  unfold gradientCost factor
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith),ENNReal.ofReal_le_ofReal (by linarith),
    ENNReal.ofReal_le_ofReal (by linarith),ENNReal.ofReal_le_ofReal (by linarith),
    ENNReal.ofReal_le_ofReal (by linarith)⟩

private theorem combine (L A T M e : ℝ≥0∞) (he : e ≤ 1) :
    16 * (L*T + L*A + A*(L*e) + M * (L*e + L*e + L*e)) ≤
      48 * L * (T + A + e*M) := by
  have hh : L * e ≤ L := mul_le_of_le_one_right zero_le he
  calc
    _ ≤ 16 * (L*T + L*A + A*L + M * (L*e + L*e + L*e)) :=
      mul_le_mul_right (add_le_add_left (add_le_add_right (mul_le_mul_right hh A) _) _) _
    _ ≤ _ + 16 * (L*T + L*T + L*A) := le_self_add
    _ = _ := by ring

variable {F : Phase} {w : Sphere} {μ : Measure Ambient} {p : ℝ≥0∞}

private theorem measurable {f : Ambient → ℝ} (hm : ∀ᵐ x ∂μ, x ∈ F.S w)
    (hf : ContinuousOn f (F.S w)) : AEStronglyMeasurable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hm]
  exact hf.aestronglyMeasurable (Volume.closed w F).measurableSet

private theorem product {v a : Ambient → ℝ} (hm : ∀ᵐ x ∂μ, x ∈ F.S w)
    (ha : AEStronglyMeasurable a μ) {A B : ℝ≥0∞} (hv : stripSup F w v ≤ A)
    (hb : eLpNorm a p μ ≤ B) :
    eLpNorm (v * a) p μ ≤ A * B := by
  refine le_trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p ha ?_) (mul_le_mul_right hb _)
  filter_upwards [hm] with x hx
  rw [Pi.mul_apply,enorm_mul]
  exact mul_le_mul_left ((le_iSup₂_of_le x hx le_rfl).trans hv) _

private theorem integrate {d t z v b u m q : Ambient → ℝ}
    (hp : 1 ≤ p) (hm : ∀ᵐ x ∂μ, x ∈ F.S w)
    (hd : ∀ x ∈ F.S w, 0 ≤ d x ∧ d x ≤ 16 * (t x + z x + |v x| * b x +
      u x * (m x + b x + |q x|)))
    (ht : ContinuousOn t (F.S w)) (hz : ContinuousOn z (F.S w))
    (hv : ContinuousOn v (F.S w)) (hb : ContinuousOn b (F.S w))
    (hu : ContinuousOn u (F.S w)) (hr : ContinuousOn m (F.S w))
    (hq : ContinuousOn q (F.S w))
    {L A T M e : ℝ≥0∞} (he : e ≤ 1)
    (h₁ : eLpNorm t p μ ≤ L*T) (h₂ : eLpNorm z p μ ≤ L*A)
    (h₃ : stripSup F w v ≤ A) (h₄ : eLpNorm b p μ ≤ L*e)
    (h₅ : stripSup F w u ≤ M) (h₆ : eLpNorm m p μ ≤ L*e)
    (h₇ : eLpNorm q p μ ≤ L*e) :
    eLpNorm d p μ ≤ 48 * L * (T + A + e*M) := by
  let V := fun x => ‖v x‖
  let S := m + b + (fun x => ‖q x‖)
  have ht' := measurable hm ht
  have hz' := measurable hm hz
  have hv' : AEStronglyMeasurable V μ := (measurable hm hv).norm
  have hb' := measurable hm hb
  have hu' := measurable hm hu
  have hr' := measurable hm hr
  have hq' := (measurable hm hq).norm
  have hS : AEStronglyMeasurable S μ := (hr'.add hb').add hq'
  have hs : eLpNorm S p μ ≤ L*e + L*e + L*e :=
    (eLpNorm_add_le (hr'.add hb') hq' hp).trans
      (add_le_add ((eLpNorm_add_le hr' hb' hp).trans (add_le_add h₆ h₄))
        (by rwa [eLpNorm_norm]))
  have hV : stripSup F w V ≤ A := by simpa only [V,stripSup,enorm_norm] using h₃
  have hh : eLpNorm d p μ ≤ ENNReal.ofReal 16 *
      eLpNorm (t + z + V * b + u * S) p μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _
    filter_upwards [hm] with x hx
    rw [Real.norm_of_nonneg (hd x hx).1,Real.norm_eq_abs]
    refine (hd x hx).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    simp only [V,S,Pi.add_apply,Pi.mul_apply,Real.norm_eq_abs]
    exact le_abs_self _
  rw [ENNReal.ofReal_ofNat] at hh
  refine hh.trans (le_trans (mul_le_mul_right ?_ _) (combine L A T M e he))
  exact (eLpNorm_add_le ((ht'.add hz').add (hv'.mul hb')) (hu'.mul hS) hp).trans
    (add_le_add ((eLpNorm_add_le (ht'.add hz') (hv'.mul hb') hp).trans
      (add_le_add ((eLpNorm_add_le ht' hz' hp).trans (add_le_add h₁ h₂))
        (product hm hb' hV h₄))) (product hm hS h₅ hs))

variable {τ : Types} {CL ε : ℝ} {g k : Field}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

local notation "W" => F.W w g d
local notation "Y" => F.vectorDLength g w W
local notation "A" => F.A₁ w g d
local notation "T" => F.firstThetaSize w g d
local notation "M" => F.M₁ w g d
local notation "K" => ENNReal.ofReal (factor CL)

include H hsmall

theorem estimate (hp : 1 ≤ p) (hm : ∀ᵐ x ∂μ, x ∈ F.S w)
    (h₁ : eLpNorm (magnitude g (F.T₁ w g d)) p μ ≤ K*T)
    (h₂ : eLpNorm (vectorSize g (F.dP g w (F.v w g d))) p μ ≤ K*A)
    (h₃ : eLpNorm (vectorSize g (F.dP g w (F.a g w))) p μ ≤ K*ENNReal.ofReal ε)
    (h₄ : eLpNorm (magnitude g (F.thetaArray g w)) p μ ≤ K*ENNReal.ofReal ε)
    (h₅ : eLpNorm (F.q g w) p μ ≤ K*ENNReal.ofReal ε) :
    eLpNorm Y p μ ≤ ENNReal.ofReal (singleCost CL) * (T + A + ENNReal.ofReal ε*M) := by
  rw [singleCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 48),ENNReal.ofReal_ofNat]
  have hv := H.inverse.regular_v H.ambient d
  have hs : stripSup F w (F.v w g d) ≤ A :=
    le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
  exact integrate hp hm
    (fun x hx => ⟨Real.sqrt_nonneg _,derivative_le H d hx (Volume.half H w hsmall x hx)⟩)
    (magnitude_continuous H (H.inverse.regular_T₁ H.ambient d))
    (gradient_continuous H hv) hv.smooth.continuousOn
    (gradient_continuous H ((H.inverse.joint_a H.ambient).restrict w))
    (LapseMultipliers.size_continuous H (H.inverse.regular_W H.ambient d).smooth.continuousOn)
    (magnitude_continuous H ((H.inverse.joint_thetaArray H.ambient).restrict w))
    ((H.inverse.joint_q H.ambient).restrict w).smooth.continuousOn
    (ENNReal.ofReal_le_one.mpr H.ambient.unit) h₁ h₂ hs h₃ le_rfl h₄ h₅

end Derivative
end Curvature.Initial.ForcedStrip.FirstNormal
