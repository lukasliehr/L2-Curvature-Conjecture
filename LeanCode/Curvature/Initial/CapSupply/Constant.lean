import Curvature.Initial.CapSupply.Trace
import Curvature.Initial.ScalarFreeze.Cap

/-!
# Constant symbol on a narrow cap

Use the narrow-cap comparison on the chordal disk of radius c.
Its support criterion is exactly the frequency band and angular
cap. The chart and the affine remainder use the same phase.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapSupply
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport band cap width extended)
open Bounds (D Bounded)
open Inversion (Seed Amplitude)
open Differentiate (unit normalization)
open Optical.NormalData (plus)
open PacketInput (Parameters Input)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


def constantCost (P : Parameters) (B c : ℝ) :=
  4 * (NarrowCap.constant B c P.scalar.Cq (1/8) * P.scalar.Cq + (√(27/64:ℝ))⁻¹)

variable {P : Parameters} {ε B c Λ : ℝ} (I : Input P ε)
    (hB : 2 ≤ B) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hh : c * (width hΛ).val ≤ 1/4)
    {ν : Sphere} {f : D} (hf : f ∈ band Λ B)
    (hs : AngleSupport f (cap ν (c * (width hΛ).val)))


theorem constantCost_nonneg (P : Parameters) (hB : 2 ≤ B) (hc : 1 ≤ c) :
    0 ≤ constantCost P B c := by
  have h := NarrowCap.constant_pos hB hc P.scalar.q_nonneg (by norm_num : (0:ℝ) < 1/8)
  have := P.scalar.q_nonneg
  unfold constantCost
  positivity

include hB hc hh in
theorem scales : NarrowCap.Scales B c Λ (width hΛ).val := by
  refine ⟨hB,hc,hΛ,(width hΛ).property.1,?_,hh.trans (by linarith [Real.pi_gt_three])⟩
  rw [show (-1/2:ℝ) = -(1/2) by ring]
  exact le_rfl

include hB hc hh hf hs

theorem support : NarrowCap.supported
    (NarrowCap.band (CapArea.frame ν) B Λ (width hΛ).val c) f.val := by
  filter_upwards [hf,hs] with ξ h₁ h₂ hξ
  by_contra hn
  apply hξ
  rw [NarrowCap.mem_band _ (scales hB hc hΛ hh),mul_comm _ c]
  exact ⟨by_contra fun h => hn (h₁ h),mem_closedBall.mp (by_contra fun h => hn (h₂ h))⟩

theorem transform_eq :
    I.phase.M plus f = NarrowCap.transform (CapArea.frame ν) B Λ (width hΛ).val
      c I.u (fun _ _ => 1) f.val := by
  have ht := support hB hc hΛ hh hf hs
  have he := (NarrowCap.band_compact (CapArea.frame ν) (scales hB hc hΛ hh)).measurableSet
  funext x
  change Bounds.integral (Inversion.p I.u plus) (fun _ => (1:ℂ)) f.val x = _
  rw [Inversion.p,Optical.NormalData.signed_plus,Bounds.integral,NarrowCap.transform,
    ← integral_indicator he]
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  filter_upwards [ht,Measure.ae_ne (volume : Measure Space) 0] with ξ hξ hn
  by_cases hx : ξ ∈ NarrowCap.band (CapArea.frame ν) B Λ (width hΛ).val c
  · rw [indicator_of_mem hx,Bounds.kernel,if_neg hn,smul_eq_mul,mul_one,mul_one,
      PhaseExponential.e,Complex.ofReal_mul,mul_assoc Complex.I,mul_comm Complex.I]
  rw [indicator_of_notMem hx,Bounds.kernel,if_neg hn,hξ hx,mul_zero,zero_smul]

theorem constant_bound :
    eLpNorm (I.phase.M plus f) 2 I.geometry.volumeG ≤ ENNReal.ofReal (constantCost P B c) * ‖f.val‖ₑ := by
  let K := NarrowCap.constant B c P.scalar.Cq (1/8)
  have hK : 0 < K := NarrowCap.constant_pos hB hc P.scalar.q_nonneg (by norm_num)
  have hC := P.scalar.q_nonneg
  have hJ : NarrowCap.Center I.u ν (1/8) := ⟨I.comparison.charts.1 ν,I.determinant ν⟩
  have hd : P.scalar.Cq * ε ∈ Icc 0 P.scalar.Cq :=
    ⟨mul_nonneg hC I.size.1.le,mul_le_of_le_one_right hC I.small.2⟩
  let F := ScalarAssembly.frozen I.u ν f
  have he : eLpNorm (I.phase.M plus f - F) 2 volume ≤ ENNReal.ofReal (K*P.scalar.Cq) * ‖f.val‖ₑ := by
    rw [transform_eq I hB hc hΛ hh hf hs,← ofReal_norm,
      ← ENNReal.ofReal_mul (mul_nonneg hK.le hC)]
    refine (NarrowCap.comparison (CapArea.frame ν) (scales hB hc hΛ hh) I.graph.smooth
      hJ (by norm_num) hC hd I.comparison.affine_bound (support hB hc hΛ hh hf hs)).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd.2 hK.le) (norm_nonneg _))
  have hm := I.comparison.frozen_mem ν f
  have hm' := (I.phase.M_continuous plus f).aestronglyMeasurable (μ := volume)
  have hb := (eLpNorm_add_le (hm'.sub hm.1) hm.1 (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (add_le_add he (I.comparison.frozen_bound ν f))
  rw [sub_add_cancel] at hb
  refine (PacketSobolev.to_metric I.geometry (by norm_num : (1:ℝ≥0∞) ≤ 2) _).trans
    ((mul_le_mul_right hb 4).trans_eq ?_)
  rw [← add_mul,← mul_assoc,← ENNReal.ofReal_add (mul_nonneg hK.le hC) (by positivity),
    show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  rfl

end Curvature.Initial.CapSupply
