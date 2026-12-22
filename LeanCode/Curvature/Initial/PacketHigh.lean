import Curvature.Initial.PacketHigh.Data
import Curvature.Initial.PacketHigh.Width

/-!
# High-shell test for the selected scalar words

For `st:scalar-assembly:selected-packet:conclusion`, the chosen
width exploits six dyadic steps of separation per unit of gain.
Neither input norm is divided out; zero blocks and the initial ball
are included.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.PacketHigh
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input Word)
open Bounds (Bounded)
open ScalarAssembly (Partitions band BallSupport extended P6 Symbol block pair)
open ScalarPacket (Band High flux leading one)
open SmoothProfile (Sizes)
open Optical.NormalData (plus)
open WordDerivatives (amplitude)
open ScalarSigns (timesRadius timesRadius_ae)
open Sobolev (classicalGradient axis)
open ShellIntegration (Shell)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {j k l : ℕ}

def factor (N : Partitions) (K B : ℝ) :=
  max 1 (ShellIntegration.constant (cost K B) N.C *
    (lowerCost K B + B + √(lowerCost K B * B)))

theorem factor_one (N : Partitions) (K B : ℝ) : 1 ≤ factor N K B := le_max_left ..

theorem lp (hB : 1 ≤ B) (h : Band D W B)
    (hb : Bounded (amplitude D W)) (f : Bounds.D) (k : ℕ) :
    lpNorm (D.phase.T plus hb (block k f)) 2 volume ≤ B * (W.V ε * ‖(block k f).val‖) := by
  have hp := D.size.1.trans_le (W.size D.small).1
  have hh := band_apply h hb f k
  have hm := ScalarAssembly.mem_of_extended ENNReal.ofReal_lt_top hh
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) hh
  rw [extended,toReal_eLpNorm hm.1,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    toReal_enorm,mul_assoc] at ht
  exact ht

theorem estimate (N : Partitions) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hs : Sizes D W K) (hf : ∀ i, Sizes D (flux W i) K)
    (h₁ : Band D one B) (h₂ : Band D W B) (h₃ : ∀ i, Band D (flux W i) B)
    (h₄ : ∀ i, Band D (leading W i) B) (hb : Bounded (amplitude D W)) :
    P6 D.phase plus hb (factor N K B * (W.V ε)^2) := by
  have hr := factor_one N K B
  refine ⟨by positivity,fun f k => ScalarAssembly.mem_of_extended ENNReal.ofReal_lt_top
    (band_apply h₂ hb f k),?_⟩
  intro f j k l hj hl
  cases j with
  | zero => omega
  | succ j =>
    have hv := D.size.1.trans_le (W.size D.small).1
    have hc := lower_nonneg hK hB
    have ha := ShellIntegration.constant_one (cost_one K B) N.C
    have ht := data hs hf h₁ h₂ h₃ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))
    have lo := lower hs hB h₂ h₄ hb f k
    obtain ⟨G,hG,hg⟩ := lo.gradient
    have hd : ‖G‖ ≤ lowerCost K B * 2^k * (W.V ε * ‖(block k f).val‖) :=
      hg.trans_eq (by ring)
    have hbr := bracket (show k + 6*l ≤ j by omega) (zero_le_one.trans hB) hc
      (mul_nonneg hv.le (norm_nonneg _)) lpNorm_nonneg (norm_nonneg _)
      (lp hB h₂ hb f k) hd
    refine (ht.weak_estimate N (ShellIntegration.block_shell f j) lo.mem hG
      (width k l) (width_mem ..)).trans ?_
    refine (mul_le_mul_of_nonneg_left hbr (by positivity)).trans ?_
    have hcost : ShellIntegration.constant (cost K B) N.C *
        (lowerCost K B + B + √(lowerCost K B * B)) ≤ factor N K B := le_max_right ..
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (sq_nonneg _))
          (by positivity)) (norm_nonneg _)) (norm_nonneg _))

theorem high (P : Parameters) (N : Partitions) {K B : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) :
    ∃ R : ℝ, 1 ≤ R ∧ High P K B R :=
  ⟨factor N K B,factor_one ..,fun _ _ => estimate N hK hB⟩

end Curvature.Initial.PacketHigh
