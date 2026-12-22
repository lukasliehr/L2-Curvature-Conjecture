import Curvature.Initial.ScalarPacket.Basic
import Curvature.Initial.BandUpper
import Curvature.Initial.SmoothProfile

/-!
# Common ratio-two upper estimates

The pair-test constant scales as V ε, hence is bounded by the
constant times V² even for the defect profiles. The same enlarged
constant covers the entire low ball.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarPacket
open Angular (Sphere Space)
open PacketInput (Parameters Input Word)
open Bounds (Profile State Bounded)
open ScalarAssembly (Partitions band BallSupport extended P1 P2 P3 P5 P6 Symbol)
open GlobalGram (Operator Agrees)
open SmoothProfile (Sizes)
open Optical.NormalData (plus minus)
open WordDerivatives (amplitude)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open ScalarAssembly (CK CK_pos)

variable {P : Parameters} {ε C K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {L : ℕ}

theorem enlarge (hs : Sizes D W C) (hc : C ≤ K) : Sizes D W K := by
  have hp := D.small.1
  have hv := hp.trans_le (W.size D.small).1
  have hb := mul_le_mul_of_nonneg_right hc hv.le
  have he := mul_le_mul_of_nonneg_right hc hp.le
  have hu := ENNReal.ofReal_le_ofReal he
  refine ⟨⟨hs.one.trans hc,hs.domain,hs.smooth,hs.off,
    fun w => (hs.background w).trans hb,fun x w => (hs.value x w).trans hb,
    fun x w => (hs.low x w).trans he,fun x w => (hs.angular x w).trans he,
    fun w => (hs.mixed w).trans hu,fun w => (hs.two w).trans hu,
    fun w => (hs.four w).trans hu,fun w => (hs.leaf w).trans hu,
    fun w => (hs.hessian w).trans hu⟩,?_⟩
  obtain ⟨b,hb,hv',hb',hr,h₁,h₃⟩ := hs.normalized
  refine ⟨b,hb,hv',hb',hr,fun w => ?_,fun w => ?_⟩
  · obtain ⟨f,hf,hh⟩ := h₁ w
    exact ⟨f,hf,hh.trans (ENNReal.ofReal_le_ofReal hc)⟩
  obtain ⟨q,hq,hh⟩ := h₃ w
  exact ⟨q,hq,hh.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right he hv.le))⟩

def bandCost (N : Partitions) (L : ℕ) (C : ℝ) := max C (N.upper L C C)

theorem bandCost_one (N : Partitions) (L : ℕ) (hc : 1 ≤ C) :
    1 ≤ bandCost N L C := hc.trans (le_max_left ..)

theorem upper_scale (N : Partitions) (L : ℕ) {v : ℝ}
    (hc : 1 ≤ C) (hv : 0 ≤ v) (he : ε ≤ v) :
    N.upper L (C*v) (C*v*ε) ≤ N.upper L C C * v := by
  have hp := zero_le_one.trans hc
  have hk := CK_pos
  unfold Partitions.upper
  conv_rhs => rw [← Real.sqrt_sq hv,← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have h : C*v*ε ≤ C*v^2 := by rw [sq,← mul_assoc]; gcongr
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hk.le))
    (Nat.cast_nonneg N.N : (0:ℝ) ≤ N.N)).trans_eq ?_
  ring

theorem band_estimate (hc : 1 ≤ C)
    (h : ∀ hb, FarPacket.Result D W N 2 L C hb) (hb : bandCost N L C ≤ B) :
    Band D W B := by
  have hv := D.small.1.le.trans (W.size D.small).1
  constructor
  · intro hm Λ hΛ f hf
    refine ((h hm).p1.extended_upper (h hm).p2 hΛ hf).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact (upper_scale N L hc hv (W.size D.small).1).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hb) hv)
  intro hm f hf
  exact ((h hm).p5.bound hf).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hb) hv)) _)

end Curvature.Initial.ScalarPacket
