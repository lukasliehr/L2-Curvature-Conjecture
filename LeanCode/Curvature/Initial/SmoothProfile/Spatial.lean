import Curvature.Initial.SmoothProfile.Amplitude
import Curvature.Initial.SmoothProfile.Measurable
import Curvature.Initial.SmoothProfile.Estimate

/-!
# Cartesian spatial gradients in the bulk and on each leaf

Use a common comparison on the ambient space and its level sets.
The final norm is the Cartesian square sum, not an operator norm.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open scoped ENNReal
open Sobolev (classicalGradient axis)

def stateCost (C : ℝ) := PacketSobolev.cost C + 4*(4*C) + PacketSobolev.cost C
def spatialCost (C K : ℝ) := 3*K*stateCost C

theorem stateCost_pos {C : ℝ} (hc : 1 ≤ C) : 0 < stateCost C := by
  have := PacketSobolev.cost_pos hc
  unfold stateCost
  positivity

theorem classical_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (x : Space) : ‖classicalGradient f x‖ ≤ 3 * ‖fderiv ℝ f x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq]
  have hi (i : Fin 3) : ‖classicalGradient f x i‖ ≤ ‖fderiv ℝ f x‖ :=
    ((fderiv ℝ f x).le_opNorm (axis i)).trans_eq (by rw [Sobolev.norm_axis,mul_one])
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hi i) 2).trans ?_
  simp
  nlinarith [sq_nonneg ‖fderiv ℝ f x‖]

variable {P : Parameters} {ε K : ℝ} (D : Input P ε) (w : Sphere)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    {W : Word} (h : Control W.value State.B K)

include D in
theorem estimate_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hs : ContDiff ℝ (∞:ℕ∞ω) f) (hp : 1 ≤ p)
    (k : X → Space) (hk : Measurable k)
    (hb : eLpNorm (fun t => fderiv ℝ f (k t)) p μ ≤ ENNReal.ofReal (PacketSobolev.cost P.C * ε)) :
    Estimate ε μ p (fun t => ‖fderiv ℝ f (k t)‖) (PacketSobolev.cost P.C) :=
  Estimate.norm D.small hp (PacketSobolev.cost_pos P.one).le
    ((hs.continuous_fderiv (by simp)).norm.measurable.comp hk) hb

theorem state_spatial (hp : 1 ≤ p) (k : X → Space) (hk : Measurable k)
    (hg : eLpNorm (fun t => fderiv ℝ D.metricError (k t)) p μ ≤
      ENNReal.ofReal (PacketSobolev.cost P.C * ε))
    (hn : eLpNorm (fun t => fderiv ℝ (D.normalError w) (k t)) p μ ≤
      ENNReal.ofReal (PacketSobolev.cost P.C * ε))
    (ha : eLpNorm (fun t => gradLog D w (k t)) p μ ≤ ENNReal.ofReal (4*P.C * ε)) :
    Estimate ε μ p (fun t => ‖fderiv ℝ (Z D w) (k t)‖) (stateCost P.C) := by
  have hm := estimate_derivative D (metric_error_smooth D) hp k hk hg
  have ho := estimate_derivative D (normal_error_smooth D w) hp k hk hn
  have hl : Estimate ε μ p (fun t => gradLog D w (k t)) (4*P.C) :=
    ⟨D.small,hp,mul_nonneg (by norm_num) P.pos.le,(gradLog_continuous D w).measurable.comp hk,ha⟩
  refine ((hm.add (hl.scale (show (0:ℝ) ≤ 4 by norm_num))).add ho).norm_mono
    (((Z_spatial D w).continuous_fderiv (by simp)).norm.measurable.comp hk) (fun t => ?_)
  exact (dZ_bound D w (k t)).trans (add_le_add (add_le_add le_rfl (lapse_first D w (k t))) le_rfl)

include D in
theorem expand_cost :
    ENNReal.ofReal (P.C * ε) ≤ ENNReal.ofReal (4*P.C * ε) :=
  ENNReal.ofReal_le_ofReal (by linarith [mul_pos P.pos D.size.1])

theorem state_two : Estimate ε volume 2 (fun x => ‖fderiv ℝ (Z D w) x‖) (stateCost P.C) := by
  have ht := inputs D w
  refine state_spatial D w (by norm_num) id measurable_id ht.metric.two ht.normal.two ?_
  refine (PacketSobolev.to_cartesian D.geometry (by norm_num : (1:ℝ≥0∞) ≤ 2) (gradLog D w)).trans ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right ht.grad_two _

theorem state_four : Estimate ε D.geometry.volumeG 4
    (fun x => ‖fderiv ℝ (Z D w) x‖) (stateCost P.C) := by
  have ht := inputs D w
  exact state_spatial D w (by norm_num) id measurable_id ht.metric.four ht.normal.four
    (ht.grad_four.trans (expand_cost D))

theorem state_leaf (s : ℝ) :
    Estimate ε (D.geometry.area w s) 2
      (fun x : D.geometry.level w s => ‖fderiv ℝ (Z D w) x.val‖) (stateCost P.C) := by
  have ht := inputs D w
  exact state_spatial D w (by norm_num) Subtype.val measurable_subtype_coe
    ((le_iSup _ s).trans (ht.metric.leaf w)) ((le_iSup _ s).trans (ht.normal.leaf w))
    ((le_iSup _ s).trans (ht.grad_leaf.trans (expand_cost D)))

include h

theorem spatial_estimate (k : X → Space)
    (ht : Estimate ε μ p (fun t => ‖fderiv ℝ (Z D w) (k t)‖) (stateCost P.C)) :
    eLpNorm (fun t => classicalGradient (spatial D W w) (k t)) p μ ≤
      ENNReal.ofReal (spatialCost P.C K * ε) := by
  refine (ht.scale (mul_nonneg (show (0:ℝ) ≤ 3 by norm_num) h.pos.le)).dominate fun t => ?_
  rw [mul_assoc]
  exact (classical_bound ..).trans (mul_le_mul_of_nonneg_left (h.derivative D w (k t)) (by norm_num))

theorem spatial_two : eLpNorm (classicalGradient (spatial D W w)) 2 volume ≤
    ENNReal.ofReal (spatialCost P.C K * ε) :=
  spatial_estimate D w h id (state_two D w)

theorem spatial_four : eLpNorm (classicalGradient (spatial D W w)) 4 D.geometry.volumeG ≤
    ENNReal.ofReal (spatialCost P.C K * ε) :=
  spatial_estimate D w h id (state_four D w)

theorem spatial_leaf : D.geometry.traceSup w (classicalGradient (spatial D W w)) ≤
    ENNReal.ofReal (spatialCost P.C K * ε) :=
  iSup_le fun s => spatial_estimate D w h Subtype.val (state_leaf D w s)

end Curvature.Initial.SmoothProfile
