import Curvature.Initial.ScalarPacket.Basic

/-!
# Band support and a weak derivative of the lower block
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

theorem block_support (f : Bounds.D) (k : ℕ) :
    BallSupport (block k f) ((2:ℝ)^k) := by
  cases k with
  | zero =>
    filter_upwards [ScalarAssembly.block_ae 0 f] with ξ he h
    exact he.trans (indicator_of_notMem (fun hξ => h.not_ge
      (by rw [pow_zero]; exact le_of_lt (show ‖ξ‖ < 1 from hξ))) _)
  | succ k =>
    rw [pow_succ']
    exact (ShellIntegration.block_shell f k).upper

theorem radius_bound (f : Bounds.D) (k : ℕ) :
    ‖(timesRadius (block k f)).val‖ ≤ 2^k * ‖(block k f).val‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [timesRadius_ae (block k f),block_support f k] with ξ hh he
  rw [hh,Bounds.radial,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  rcases le_or_gt ‖ξ‖ ((2:ℝ)^k) with h|h
  · exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  rw [he h,norm_zero,mul_zero,mul_zero]

theorem band_apply (h : Band D W B) (hb : Bounded (amplitude D W))
    (f : Bounds.D) (k : ℕ) :
    extended (D.phase.T plus hb (block k f)) ≤ ENNReal.ofReal (B*W.V ε) * ‖(block k f).val‖ₑ := by
  cases k with
  | zero =>
    refine h.ball hb ?_
    exact Filter.Eventually.mono (block_support f 0) fun _ he hx => he (lt_of_le_of_lt (by norm_num) hx)
  | succ k =>
    have hp : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    exact h.band hb hp ((ShellIntegration.block_shell f k).band hp)

theorem weighted_apply (h : Band D W B) (hb : Bounded (amplitude D W))
    (f : Bounds.D) (k : ℕ) :
    extended (D.phase.T plus hb (timesRadius (block k f))) ≤
      ENNReal.ofReal (B*W.V ε) * ‖(timesRadius (block k f)).val‖ₑ := by
  cases k with
  | zero =>
    apply h.ball hb
    filter_upwards [block_support f 0,timesRadius_ae (block 0 f)] with ξ he hh hx
    rw [hh,Bounds.radial,he (lt_of_le_of_lt (by norm_num) hx),smul_zero]
  | succ k =>
    have hp : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    apply h.band hb hp
    have hh := (ShellIntegration.block_shell f k).band hp
    filter_upwards [hh,timesRadius_ae (block (k+1) f)] with ξ he hv hx
    rw [hv,Bounds.radial,he hx,smul_zero]

def lowerCost (K B : ℝ) := √3 * (B + WordDerivatives.C₀ * K)

theorem C₀_nonneg : 0 ≤ WordDerivatives.C₀ := Real.sqrt_nonneg _

theorem lower_nonneg (hk : 1 ≤ K) (hb : 1 ≤ B) : 0 ≤ lowerCost K B := by
  have hc := C₀_nonneg
  unfold lowerCost
  positivity

theorem lower (hs : Sizes D W K) (hB : 1 ≤ B) (h : Band D W B)
    (ht : ∀ i, Band D (leading W i) B) (hb : Bounded (amplitude D W))
    (f : Bounds.D) (k : ℕ) :
    WordDerivatives.Bound (D.phase.T plus hb (block k f))
      (lowerCost K B * W.V ε * 2^k * ‖(block k f).val‖) := by
  have hv := (W.size D.small).1
  have he := D.size.1
  have hp := he.trans_le hv
  have hc := C₀_nonneg
  have hk := hs.one
  have hm := ScalarAssembly.mem_of_extended ENNReal.ofReal_lt_top (band_apply h hb f k)
  have ht' (i : Fin 3) : extended (D.phase.T plus (WordDerivatives.leading_bounded hs i)
      (timesRadius (block k f))) ≤
      ENNReal.ofReal (B * W.V ε) * ‖(timesRadius (block k f)).val‖ₑ := by
    have hu : Bounded (amplitude D (leading W i)) := by
      rw [ScalarPacket.leading_eq]
      exact WordDerivatives.leading_bounded hs i
    have hh := weighted_apply (ht i) hu f k
    simp only [ScalarPacket.leading_eq,ScalarPacket.leading_size] at hh
    exact hh
  have hh := WordDerivatives.estimate hs (block k f) hm (by positivity : 0 ≤ B * W.V ε) ht'
  obtain ⟨G,hG,hg⟩ := hh.gradient
  refine ⟨hm,hh.one,G,hG,hg.trans ?_⟩
  have hh₀ : √3 * (B*W.V ε + WordDerivatives.C₀*K*ε) ≤ lowerCost K B * W.V ε := by
    unfold lowerCost
    rw [mul_assoc (√3),add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hv (by positivity))) (by positivity)
  rw [mul_assoc _ ((2:ℝ)^k)]
  exact mul_le_mul hh₀ (radius_bound f k) (norm_nonneg _) (mul_nonneg (lower_nonneg hk hB) hp.le)

end Curvature.Initial.PacketHigh
