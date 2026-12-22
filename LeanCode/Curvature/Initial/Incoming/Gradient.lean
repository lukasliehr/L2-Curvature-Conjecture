import Curvature.Initial.Incoming.Gradient.Leaf

/-!
# Integrating the fourth-power estimate

Use the area lower bound on each closed slice before integrating
in time, then compare the product measure with geometric volume.
-/

open Filter MeasureTheory Set
open scoped NNReal ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Incoming
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength)
open SpatialBounds (vLength DqLength DvLength D2aLength thetaSize v)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open GraphExtension (plus)
open FirstOrder (product product_eq)
open Propagation (Vanishes)

theorem product_power {b : ℝ} {F : Label → ℝ} (h : ContinuousOn F (box b))
    {n : ℕ} (hn : 1 ≤ n) :
    eLpNorm F n (product b) ^ n =
      ∫⁻ s in times b, eLpNorm (fun y => F (s,y)) n volume ^ n := by
  have hp {E : Type} [MeasurableSpace E] {μ : Measure E} (v : E → ℝ) :
      eLpNorm v n μ ^ n = ∫⁻ x, ‖v x‖ₑ ^ n ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := μ) (p := (n : ℝ≥0))
      (show (n : ℝ≥0) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega))
  have hm : AEMeasurable (fun z => ‖F z‖ₑ ^ n) (product b) :=
    (h.aemeasurable (GraphMeasures.measurable_box b)).enorm.pow_const n
  rw [hp,product_eq]
  rw [product_eq] at hm
  rw [lintegral_prod _ hm]
  exact lintegral_congr fun _ => (hp _).symm

theorem measure_change {p : ℝ≥0∞} {μ ν : Measure Label} (hm : μ ≤ (8:ℝ≥0∞) • ν)
    (hp : 1 ≤ p) (F : Label → ℝ) : eLpNorm F p μ ≤ 8 * eLpNorm F p ν := by
  refine (eLpNorm_le_of_measure_le_smul hm).trans (mul_le_mul_left ?_ _)
  have he : (1 / p).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one,one_div]; exact ENNReal.inv_le_one.mpr hp)
  exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 8) he).trans_eq
    (ENNReal.rpow_one _)

theorem integrate_four {b : ℝ} {g : Field} {f dt W T : Label → ℝ}
    (m : GraphMeasures.Data b g f dt) (p : Continuity.Prefix b f dt)
    (hdata : ∃ k, Local.Prepared 1 g k)
    (hw : Vanishes b W) (ht : Vanishes b T)
    (hleaf : ∀ s ∈ times b,
      eLpNorm (fun y => W (s,y)) 4 volume ^ 4 ≤
        eLpNorm (fun y => W (s,y)) 2 volume ^ 2 *
        eLpNorm (fun y => 2 * T (s,y)) 2 volume ^ 2)
    {B : ℝ≥0∞} (hB : B < ⊤) (h₁ : leafSup b g f 2 W ≤ B) (h₂ : bulk b g f 2 T ≤ B) :
    bulk b g f 4 W ≤ 128 * B := by
  obtain ⟨k,hk⟩ := hdata
  obtain ⟨A,ha⟩ := hw
  obtain ⟨C,hc⟩ := ht
  have hd : eLpNorm T 2 (product b) ≤ 8 * B := by
    rw [Propagation.Norms.transfer p hk hc] at h₂
    exact (measure_change (FirstOrder.chart_compare m).1 (by norm_num) _).trans
      (mul_le_mul_right h₂ _)
  have hi : eLpNorm W 4 (product b) ^ 4 ≤
      ((8*B)^2 * 4) * eLpNorm T 2 (product b) ^ 2 := by
    have H₄ := product_power ha.cont (by decide : 1 ≤ 4)
    have H₂ := product_power hc.cont (by decide : 1 ≤ 2)
    norm_num only [Nat.cast_ofNat] at H₄ H₂
    rw [H₄,H₂,← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_)
    have hx : eLpNorm (fun y => W (s,y)) 2 volume ≤ 8 * B :=
      (FirstOrder.leaf_lower m hs (by norm_num) _).trans
        (mul_le_mul_right ((le_iSup₂_of_le s hs le_rfl).trans h₁) _)
    have he : eLpNorm (fun y => 2 * T (s,y)) 2 volume =
        2 * eLpNorm (fun y => T (s,y)) 2 volume := by
      change eLpNorm ((2:ℝ) • (fun y => T (s,y))) 2 volume = _
      rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    refine (hleaf s hs).trans ?_
    rw [he,mul_pow,show (2:ℝ≥0∞)^2 = 4 by norm_num,← mul_assoc]
    exact mul_le_mul_left (mul_le_mul_left (ENNReal.pow_le_pow_left hx) _) _
  rw [Propagation.Norms.transfer p hk ha]
  refine (measure_change (FirstOrder.chart_compare m).2 (by norm_num) W).trans ?_
  apply (ENNReal.pow_le_pow_left_iff (by decide : (4:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow]
  refine (mul_le_mul_right (hi.trans (mul_le_mul_right (ENNReal.pow_le_pow_left hd) _)) _).trans ?_
  refine le_trans (b := 67108864 * B^4) (le_of_eq (by ring)) ?_
  exact mul_le_mul_left (by norm_num) _

variable {C ε b : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : NormalizedPrefix C ε g₀ k₀ Q u b)
local notation "g" => (rotate Q g₀)
local notation "k" => (rotate Q k₀)
local notation "f" => u.solution.f
local notation "dt" => u.solution.dt
local notation "a" => H.prefix.cap
include H

theorem grad_four {B : ℝ≥0∞} (hB : B < ⊤) (h₁ : leafSup b g f 2 (gradLength a g f dt) ≤ B)
    (h₂ : bulk b g f 2 (tangentLength a g f dt) ≤ B) :
    bulk b g f 4 (gradLength a g f dt) ≤ 128 * B := by
  obtain ⟨c,_,_,h,he⟩ := PrefixTilt.extension H
  exact integrate_four H.measures H.prefix ⟨k,H.rotated.local_data⟩
    (PrefixTilt.grad_decay h H.prefix he) (PrefixTilt.tangent_decay h H.prefix he)
    (fun _ hs => leaf_fourth H.measures h H.prefix he hs) hB h₁ h₂

end Curvature.Initial.Incoming
