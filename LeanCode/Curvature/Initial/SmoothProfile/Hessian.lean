import Curvature.Initial.SmoothProfile.Spatial

/-!
# Mixed Hessian of the scalar profile

Test on an ambient unit vector and a leaf-tangent unit vector.
The metric and normal use Cartesian second derivatives and the
Christoffel correction. The lapse uses the angularly selected
Hessian of its logarithm instead.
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
open ForcedStrip.Low (symbolLength)

variable {P : Parameters} {ε K : ℝ} (D : Input P ε) (w : Sphere)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def correctedBound (f : Space → E) (x : Space) :=
  4 * ‖fderiv ℝ (fderiv ℝ f) x‖ + 108 * (‖fderiv ℝ f x‖ * symbolLength D.g x)

def correctedCost (C : ℝ) :=
  4 * PacketSobolev.cost C + 108 * (PacketSobolev.cost C * C)

def stateHessian (x : Space) :=
  correctedBound D D.metricError x +
    (2 * hessLog D w x + 32 * (gradLog D w x * gradLog D w x)) +
    correctedBound D (D.normalError w) x

def stateHessianCost (C : ℝ) :=
  correctedCost C + (2*C + 32*(C*C)) + correctedCost C

def hessianCost (C K : ℝ) :=
  (4*K)*(stateCost C*stateCost C) + K*stateHessianCost C

theorem corrected_le (f : Space → E) (x v u : Space) (hv : ‖v‖ ≤ 2) (hu : ‖u‖ ≤ 2) :
    ‖corrected f x v u (D.geometry.metric.Γ x v u)‖ ≤ correctedBound D f x := by
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · refine (ContinuousLinearMap.le_opNorm _ u).trans ?_
    have he := ((fderiv ℝ (fderiv ℝ f) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_left hv (ContinuousLinearMap.opNorm_nonneg _))
    exact (mul_le_mul he hu (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hc : 0 ≤ symbolLength D.g x := norm_nonneg _
  have he : ‖D.geometry.metric.Γ x v u‖ ≤ 27 * symbolLength D.g x * 2 * 2 :=
    (gamma D x v u).trans (mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity))
      hu (norm_nonneg _) (by positivity))
  exact ((fderiv ℝ f x).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left he (ContinuousLinearMap.opNorm_nonneg _)).trans_eq (by ring))

theorem state_hessian_le {x v u : Space} (hv : (v,u) ∈ (D.geometry.phase w).tests x) :
    ‖corrected (Z D w) x v u (D.geometry.metric.Γ x v u)‖ ≤ stateHessian D w x := by
  have ha := Metric.unit D.geometry x hv.1
  have hb := Metric.unit D.geometry x hv.2.1
  exact (corrected_Z D w x v u _).trans
    (add_le_add (add_le_add (corrected_le D _ x v u ha hb) (lapse_second_le D w x hv))
      (corrected_le D _ x v u ha hb))

theorem corrected_estimate {ι : Type} [Fintype ι] {f : Space → EuclideanSpace ℝ ι}
    (hs : ContDiff ℝ (∞:ℕ∞ω) f) (ht : PacketSobolev.Result D f)
    (hg : Estimate ε D.geometry.volumeG 4 (symbolLength D.g) P.C) :
    Estimate ε D.geometry.volumeG 2 (correctedBound D f) (correctedCost P.C) := by
  have he := estimate_derivative D (hs.fderiv_right (m := (∞:ℕ∞ω)) (by simp))
    (by norm_num : (1:ℝ≥0∞) ≤ 2) id measurable_id ht.second
  have hd := estimate_derivative D hs (by norm_num : (1:ℝ≥0∞) ≤ 4) id measurable_id ht.four
  exact (he.scale (by norm_num : (0:ℝ) ≤ 4)).add
    ((hd.mul hg).scale (by norm_num : (0:ℝ) ≤ 108))

theorem state_hessian_estimate :
    Estimate ε D.geometry.volumeG 2 (stateHessian D w) (stateHessianCost P.C) := by
  have h := inputs D w
  have hg : Estimate ε D.geometry.volumeG 4 (symbolLength D.g) P.C :=
    ⟨D.small,by norm_num,P.pos.le,(symbols_continuous D).measurable,h.gamma⟩
  have hh : Estimate ε D.geometry.volumeG 2 (hessLog D w) P.C :=
    ⟨D.small,by norm_num,P.pos.le,hessLog_measurable D w,h.hess⟩
  have hl : Estimate ε D.geometry.volumeG 4 (gradLog D w) P.C :=
    ⟨D.small,by norm_num,P.pos.le,(gradLog_continuous D w).measurable,h.grad_four⟩
  exact ((corrected_estimate D (metric_error_smooth D) h.metric hg).add
    ((hh.scale (show (0:ℝ) ≤ 2 by norm_num)).add
      ((hl.mul hl).scale (show (0:ℝ) ≤ 32 by norm_num)))).add
    (corrected_estimate D (normal_error_smooth D w) h.normal hg)

variable {W : Word} (h : Control W.value State.B K)
include h

theorem hessian_le (x : Space) :
    ‖(D.geometry.phase w).realSize (spatial D W w) x‖ ≤
      4*K * (‖fderiv ℝ (Z D w) x‖ * ‖fderiv ℝ (Z D w) x‖) + K * stateHessian D w x := by
  obtain ⟨⟨v,u⟩,hv,he,_⟩ := (D.geometry.phase w).real_attained (mem_univ x) (spatial D W w)
  rw [← he,norm_norm]
  have hi := h.corrected (Z_mem D w x) (Z_spatial D w).contDiffAt v u (D.geometry.metric.Γ x v u)
  refine hi.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left
    (state_hessian_le D w hv) h.pos.le))
  have hl (a : Space) (ha : ‖a‖ ≤ 2) : ‖fderiv ℝ (Z D w) x a‖ ≤ ‖fderiv ℝ (Z D w) x‖ * 2 :=
    ((fderiv ℝ (Z D w) x).le_opNorm a).trans
      (mul_le_mul_of_nonneg_left ha (ContinuousLinearMap.opNorm_nonneg _))
  have hk := h.pos
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (hl v (Metric.unit D.geometry x hv.1)) hk.le)
    (hl u (Metric.unit D.geometry x hv.2.1)) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem hessian :
    eLpNorm ((D.geometry.phase w).realSize (spatial D W w)) 2 D.geometry.volumeG ≤
      ENNReal.ofReal (hessianCost P.C K * ε) := by
  have ht := state_four D w
  exact (((ht.mul ht).scale (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.pos.le)).add
    ((state_hessian_estimate D w).scale h.pos.le)).dominate (hessian_le D w h)

end Curvature.Initial.SmoothProfile
