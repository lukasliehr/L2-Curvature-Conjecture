import Curvature.Green.LogLapse.Energy.Data
import Curvature.Optical.Lapse.Trace
import Curvature.ReferenceLapse.Differentiated.Leaf

/-!
# Trace bounds with the root extracted

For `st:fd109-1:lapse-traces`. When the two factors in the trace lemma have a common bound A, the
norm of the restriction to a plane is at most `m K³ A`. The bound A may be infinite. The lemma is
applied to the differential and the Hessian of a function and to the function itself.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Green.LogLapse (P dK)
open Harmonic (X volumeMeasure)
open SpatialCap (Comparable)
open Tensor (RegularOn covariantDerivative smooth_covariantDerivative smooth_scalar)

local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => Initial.basis

/-- The root of a trace bound. -/
theorem trace_root {x a d A : ℝ≥0∞} {m K : ℝ} (hm : 2 ≤ m) (hK : 1 ≤ K)
    (h : x ^ m ≤ ENNReal.ofReal m * ENNReal.ofReal K ^ 3 * a ^ (m-1) * d) (ha : a ≤ A)
    (hd : d ≤ A) : x ≤ ENNReal.ofReal (m * K ^ 3) * A := by
  have hm₀ : 0 < m := zero_lt_two.trans_le hm
  have h₁ : (1:ℝ) ≤ m * K ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_two.trans hm) (one_le_pow₀ hK)
  have hc : ENNReal.ofReal m * ENNReal.ofReal K ^ 3 = ENNReal.ofReal (m * K ^ 3) := by
    rw [ENNReal.ofReal_mul hm₀.le,ENNReal.ofReal_pow (zero_le_one.trans hK)]
  have hc' : (1:ℝ≥0∞) ≤ ENNReal.ofReal (m * K ^ 3) := ENNReal.one_le_ofReal.mpr h₁
  refine (ENNReal.rpow_le_rpow_iff hm₀).mp (h.trans ?_)
  rw [hc,mul_assoc,ENNReal.mul_rpow_of_nonneg _ _ hm₀.le]
  have hr := ENNReal.rpow_le_rpow ha (by linarith only [hm] : 0 ≤ m-1)
  refine mul_le_mul' ?_ ((mul_le_mul' hr hd).trans_eq ?_)
  · calc _ = ENNReal.ofReal (m * K ^ 3) ^ (1:ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le hc' (one_le_two.trans hm)
  · conv_lhs => rw [← ENNReal.rpow_one A,← ENNReal.rpow_mul,one_mul]
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith only [hm]) zero_le_one,sub_add_cancel]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField S M} (hg : IsRiemannian S g) {K : ℝ} (e : X ≃ₘ^∞⟮S,S⟯ M)
    (hK : 1 ≤ K) (hc : ∀ x, Comparable K (inducedField S S e g x)) {A : ℝ≥0∞} (v : ℝ)
include hK hc

/-- The trace of a smooth tensor field with a common bound of both factors. -/
theorem tensor_root {r : ℕ} {F : Tensor.Field X M 0 r} (hF : RegularOn b₀ ∞ F univ) {m p q : ℝ}
    (hm : 2 ≤ m) (hp : 1 < p) (hq : (m-1) * (p/(p-1)) = q)
    (h₁ : eLpNorm (fun x => hg.tensorNorm (F x)) (ENNReal.ofReal q) (volumeMeasure hg) ≤ A)
    (h₂ : eLpNorm (fun x => hg.tensorNorm (covariantDerivative b₀ hg.toSmoothMetric F x))
      (ENNReal.ofReal p) (volumeMeasure hg) ≤ A) :
    eLpNorm (fun x => hg.tensorNorm (F x)) (ENNReal.ofReal m) (ChartData.area hg e v) ≤
      ENNReal.ofReal (m * K ^ 3) * A := by
  rcases eq_top_or_lt_top A with hA | hA
  · have h₀ : ENNReal.ofReal (m * K ^ 3) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [hA,ENNReal.mul_top h₀]
    exact le_top
  have hD := smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hF
  have hF' : RegularOn b₀ 1 F univ := fun χ hχ i j => (hF χ hχ i j).of_le (by simp)
  have ht := trace_tensor hg e hK hc hm hp hF' (by
    rw [hq]
    exact ⟨(hg.continuous_tensorNorm_regular hF.coarea).aestronglyMeasurable,h₁.trans_lt hA⟩)
      ⟨(hg.continuous_tensorNorm_regular hD.coarea).aestronglyMeasurable,h₂.trans_lt hA⟩
  rw [hq] at ht
  exact trace_root hm hK ((le_iSup (fun v => eLpNorm (fun x => hg.tensorNorm (F x))
    (ENNReal.ofReal m) (ChartData.area hg e v) ^ m) v).trans ht) h₁ h₂

section Functions
variable {f : M → ℝ} (hf : ContMDiff S 𝓘(ℝ,ℝ) ∞ f)
include hf

/-- The trace of the differential of a function. -/
theorem differential_root {p q : ℝ} (hp : 1 < p) (hq : p/(p-1) = q)
    (h₁ : eLpNorm (hg.differentialNorm f) (ENNReal.ofReal q) (volumeMeasure hg) ≤ A)
    (h₂ : eLpNorm (P hg f) (ENNReal.ofReal p) (volumeMeasure hg) ≤ A) :
    eLpNorm (hg.differentialNorm f) 2 (ChartData.area hg e v) ≤ ENNReal.ofReal (2 * K ^ 3) * A := by
  have he : (fun x => hg.tensorNorm (covariantDerivative b₀ hg.toSmoothMetric
      (Tensor.scalar X f) x)) = hg.differentialNorm f :=
    ReferenceLapse.gradientLength_differential hg hf
  have h := tensor_root hg e hK hc v (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ
    (smooth_scalar b₀ isOpen_univ hf.contMDiffOn)) le_rfl hp
      (q := q) (by rw [← hq]; ring) (by rw [he]; exact h₁) h₂
  rwa [he,ENNReal.ofReal_ofNat] at h

/-- The trace of the Hessian of a function. -/
theorem hessian_root {p q : ℝ} (hp : 1 < p) (hq : p/(p-1) = q)
    (h₁ : eLpNorm (P hg f) (ENNReal.ofReal q) (volumeMeasure hg) ≤ A)
    (h₂ : eLpNorm (dK hg (Tensor.hessian b₀ hg.toSmoothMetric f)) (ENNReal.ofReal p)
      (volumeMeasure hg) ≤ A) :
    eLpNorm (P hg f) 2 (ChartData.area hg e v) ≤ ENNReal.ofReal (2 * K ^ 3) * A := by
  have h := tensor_root hg e hK hc v (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ
    (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ
      (smooth_scalar b₀ isOpen_univ hf.contMDiffOn))) le_rfl hp
        (q := q) (by rw [← hq]; ring) h₁ h₂
  rwa [ENNReal.ofReal_ofNat] at h

/-- The fourth norm of a function on a plane. -/
theorem function_root (h₁ : eLpNorm f 6 (volumeMeasure hg) ≤ A)
    (h₂ : eLpNorm (hg.differentialNorm f) 2 (volumeMeasure hg) ≤ A) :
    eLpNorm f 4 (ChartData.area hg e v) ≤ ENNReal.ofReal (4 * K ^ 3) * A := by
  rcases eq_top_or_lt_top A with hA | hA
  · have h₀ : ENNReal.ofReal (4 * K ^ 3) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [hA,ENNReal.mul_top h₀]
    exact le_top
  have he : derivativeLength hg f = hg.differentialNorm f := funext fun x => by
    obtain ⟨b,hb⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
    have h := DivCurl.differentialNorm_sq hg f ⟨b,hb⟩
    rw [derivativeLength_frame hg b hb,← Real.sqrt_sq (hg.differentialNorm_nonneg f x),h]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    rw [Real.norm_eq_abs,sq_abs]
    rfl
  have h₆ : (4-1:ℝ) * (2/(2-1)) = 6 := by norm_num
  have o₂ : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have o₆ : ENNReal.ofReal 6 = 6 := ENNReal.ofReal_ofNat 6
  have o₄ : ENNReal.ofReal 4 = 4 := ENNReal.ofReal_ofNat 4
  have ht := trace_array hg e hK hc (m := 4) (p := 2) (by norm_num) one_lt_two
    (hf.of_le (by simp)) (by
      rw [h₆,o₆]
      exact ⟨hf.continuous.aestronglyMeasurable,h₁.trans_lt hA⟩) (by
      rw [he,o₂]
      exact ⟨(hg.continuous_differentialNorm (hf.of_le (by simp))).aestronglyMeasurable,
        h₂.trans_lt hA⟩)
  rw [h₆,he,o₂,o₆] at ht
  have h := trace_root (by norm_num) hK ((le_iSup (fun v => eLpNorm f (ENNReal.ofReal 4)
    (ChartData.area hg e v) ^ (4:ℝ)) v).trans ht) h₁ h₂
  rwa [o₄] at h

end Functions
end Curvature.Optical.Lapse
