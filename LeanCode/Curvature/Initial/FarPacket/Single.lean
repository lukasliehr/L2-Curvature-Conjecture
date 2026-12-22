import Curvature.Initial.FarPacket.Low
import Curvature.Initial.AuxiliaryMetric.Density

/-!
# Single packets on all frequency bands
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.FarPacket
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open PacketInput (Parameters Input Word)
open Inversion (Seed Amplitude)
open WordDerivatives (amplitude)
open SmoothProfile (Sizes)
open ScalarAssembly (Partitions P1 P2 P3 P5 Tangent band width AngleSupport BallSupport cap K₁)
open Optical.NormalData (plus)
open Differentiate (normalization)
open DiagonalCaps (Side Caps)
open Bounds (Bounded)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε B c Λ : ℝ} (D : Input P ε) (W : Word)

open ScalarAssembly (extended)

theorem high (hb : Bounded (amplitude D W)) (hB : 2 ≤ B) (hc : 1 ≤ c)
    (hΛ : 1 ≤ Λ) (hh : c * (width hΛ).val ≤ 1/4) {ν : Sphere} {f : Bounds.D}
    (hf : f ∈ band Λ B) (hs : AngleSupport f (cap ν (c * (width hΛ).val))) :
    extended (D.phase.T plus hb f) ≤
      ENNReal.ofReal (2 * CapSupply.scalarCost P B c * cost P W * W.V ε) * ‖f.val‖ₑ := by
  have he := CapSupply.scalar_bound D hB hc hΛ hh hf hs (symbol D W)
  have he' : D.phase.T plus (symbol D W).bounded f = D.phase.T plus hb f := by
    change Bounds.integral _ (CapSupply.amplitude _ _) _ = Bounds.integral _ (amplitude D W) _
    rw [symbol_eq]
  rw [he',D.volume_eq] at he
  have hr : (2:ℝ)^(3/(2*(2:ℝ≥0∞).toReal)) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine (AuxiliaryMetric.compare D.graph.metric D.graph.comparable _ 2).1.trans
    ((mul_le_mul' (ENNReal.ofReal_le_ofReal hr) he).trans_eq ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  simp only [mul_assoc]

def radius (N : Partitions) (B : ℝ) := B * (4 * N.C)^2

def singleCost (P : Parameters) (W : Word) (N : Partitions) (B : ℝ) :=
  max (lowCost P W (radius N B)) (2 * CapSupply.scalarCost P B N.C * cost P W)

theorem radius_two (N : Partitions) (hB : 2 ≤ B) : 2 ≤ radius N B :=
  hB.trans (le_mul_of_one_le_right (by linarith)
    (one_le_pow₀ (by linarith only [N.constant])))

variable (N : Partitions) (hB : 2 ≤ B) {C : ℝ} (hc : 1 ≤ C)
    (hc' : singleCost P W N B ≤ C) (hb : Bounded (amplitude D W))
include hB hc hc'

omit hc in
theorem ball {f : Bounds.D} (hf : BallSupport f (radius N B)) :
    extended (D.phase.T plus hb f) ≤ ENNReal.ofReal (C * W.V ε) * ‖f.val‖ₑ :=
  (low D W (zero_lt_two.trans_le (radius_two N hB)) hb hf).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hc') (pos D W).le)) _)

theorem p1 : P1 D.phase plus hb N B (C * W.V ε) := by
  refine ⟨hB,mul_nonneg (zero_le_one.trans hc) (pos D W).le,?_⟩
  intro Λ hΛ ν f hf hs
  by_cases hh : (4 * N.C)^2 ≤ Λ
  · have hp := zero_lt_one.trans_le hΛ
    have hr : N.C * (width hΛ).val ≤ 1/4 := by
      change N.C * Λ^(-(1/2:ℝ)) ≤ _
      rw [Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv,
        div_le_iff₀ (by positivity)]
      linarith only [Real.le_sqrt_of_sq_le hh]
    exact (high D W hb hB N.constant hΛ hr hf hs).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hc') (pos D W).le)) _)
  apply ball D W N hB hc' hb
  change ∀ᵐ ξ ∂volume, ‖ξ‖ ∉ Icc (Λ/B) (B*Λ) → f.val ξ = 0 at hf
  exact hf.mono fun _ he hx => he (fun h => hx.not_ge (h.2.trans
    (mul_le_mul_of_nonneg_left (le_of_not_ge hh) (by linarith))))

theorem p5 : P5 D.phase plus hb (C * W.V ε) :=
  ⟨mul_nonneg (zero_le_one.trans hc) (pos D W).le,fun hf =>
    ball D W N hB hc' hb (hf.mono fun _ he hx => he ((radius_two N hB).trans_lt hx))⟩

end Curvature.Initial.FarPacket
