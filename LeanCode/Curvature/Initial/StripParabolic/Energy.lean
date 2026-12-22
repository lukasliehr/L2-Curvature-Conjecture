import Curvature.Initial.StripParabolic.Slice

/-!
# Uniform absorption on the closed interval

The heat constant is common to the entire interval of Fourier
orders from −3/2 to 0. No time integral of a varying multiplier
is needed. Compare the continuous norms of the actual fields.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open BranchEnergy (Path down l2_pair l2_mul)
open PlanarHeat (I l2)
open Parabolic (laplace)

structure Order (b : ℝ) : Prop where
  lower : -3/2 ≤ b
  upper : b ≤ 0

namespace Order
variable {b : ℝ} (h : Order b)
include h
theorem abs : |b| ≤ 3/2 := abs_le.mpr ⟨by linarith [h.lower],by linarith [h.upper]⟩
theorem step : |b+1| ≤ 3/2 := abs_le.mpr ⟨by linarith [h.lower],by linarith [h.upper]⟩
theorem base : b ≤ 3 := by linarith [h.upper]
theorem trace : b+1 ≤ 3 := by linarith [h.upper]
theorem high : b+2 ≤ 3 := by linarith [h.upper]
end Order

def cost (M : ℝ) := (1+M) * (24*M^2)
def threshold (M : ℝ) := (192*M^2)⁻¹

theorem cost_one {M : ℝ} (hm : 1 ≤ M) : 1 ≤ cost M := by
  apply one_le_mul_of_one_le_of_one_le <;> nlinarith

theorem threshold_pos {M : ℝ} (hm : 1 ≤ M) : 0 < threshold M := by
  have := zero_lt_one.trans_le hm
  unfold threshold
  positivity

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {r b M δ : ℝ}

theorem l2_weighted {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {u : ℝ → E} {v : ℝ → F} {w : ℝ → G}
    (hv : ContinuousOn v (I r)) (hw : ContinuousOn w (I r))
    (h : ∀ t ∈ I r, ‖u t‖ ≤ α * ‖v t‖ + β * ‖w t‖) :
    l2 r u ≤ α * l2 r v + β * l2 r w := by
  have ha := (continuousOn_const (c := α)).mul hv.norm
  have hb := (continuousOn_const (c := β)).mul hw.norm
  refine (l2_pair ha hb (u := u) fun t ht => ?_).trans
    (add_le_add (l2_mul hv hα fun t _ => ?_) (l2_mul hw hβ fun t _ => ?_))
  · simpa only [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg hα (norm_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg hβ (norm_nonneg _))] using h t ht
  · exact (Real.norm_of_nonneg (mul_nonneg hα (norm_nonneg _))).le
  · exact (Real.norm_of_nonneg (mul_nonneg hβ (norm_nonneg _))).le

variable (P N H : Path r) (o : Order b)

def residual (t : ℝ) := down b o.base (P.dt t) - laplace b 2 ℂ (down (b+2) o.high (P.val t))

theorem heat (hr : -2 < r) (ht : r ≤ 2) (hz : P.val (-2) = 0) :
    P.top (b+1) o.trace + (P.bulk (b+2) o.high + P.rate b o.base) ≤
      12 * l2 r (residual P o) := by
  let i := Hs.lower (d := 2) (E := ℂ) (by linarith : b ≤ b+1)
  let j := Hs.lower (d := 2) (E := ℂ) (by linarith : b+1 ≤ b+2)
  let u := down (b+2) o.high ∘ P.val
  let v := down b o.base ∘ P.dt
  have hd (t) (h : t ∈ I r) : HasDerivWithinAt (i ∘ j ∘ u) (v t) (I r) t := by
    have he : i ∘ j ∘ u = down b o.base ∘ P.val := by
      funext s
      simp only [i,j,u,Function.comp_apply,down,Hs.lower_trans]
    rw [he]
    exact ((down b o.base).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (P.has t h)
  have he := PlanarHeat.estimate (Parabolic.HeatInverse.complexModel b 2)
    hr ht (P.low_cont (b+2) o.high) (P.low_jet b o.base) (by simp [hz]) hd
  have ht' : j ∘ u = down (b+1) o.trace ∘ P.val := by
    funext s
    simp only [j,u,Function.comp_apply,down,Hs.lower_trans]
  change PlanarHeat.sup r (j ∘ u) + (l2 r u + l2 r v) ≤
    12 * l2 r (fun t => v t + (-laplace b 2 ℂ) (u t)) at he
  rw [ht'] at he
  simpa only [neg_apply,← sub_eq_add_neg] using! he

theorem absorb (hr : -2 < r) (ht : r ≤ 2) (hz : P.val (-2) = 0)
    (hm : 1 ≤ M) (hδ : 0 ≤ δ) (hs : δ ≤ threshold M)
    (h : ∀ t ∈ I r, ‖residual P o t‖ ≤
      M^2 * ‖down b o.base (H.val t)‖ + (8*M^2*δ) *
        (‖down (b+2) o.high (P.val t)‖ + ‖down b o.base (P.dt t)‖))
    (hn : ∀ t ∈ I r, ‖down b o.base (N.val t)‖ ≤ M *
      (‖down b o.base (P.dt t)‖ + 2*(M*δ*‖down (b+2) o.high (P.val t)‖))) :
    P.bulk (b+2) o.high + P.top (b+1) o.trace + N.bulk b o.base ≤ cost M * H.bulk b o.base := by
  have hp := zero_lt_one.trans_le hm
  have hx : δ * (192*M^2) ≤ 1 := (le_div_iff₀ (by positivity)).mp (by rw [one_div]; exact hs)
  have hc : 2 * (M*δ) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right (show 2*M ≤ 192*M^2 by nlinarith) hδ]
  have hb := P.low_cont (b+2) o.high
  have hj := P.low_jet b o.base
  let W := fun t => ‖down (b+2) o.high (P.val t)‖ + ‖down b o.base (P.dt t)‖
  have hw : ContinuousOn W (I r) := hb.norm.add hj.norm
  have he (t : ℝ) : ‖W t‖ = W t := Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hl : l2 r W ≤ P.bulk (b+2) o.high + P.rate b o.base :=
    l2_pair hb hj fun t _ => (he t).le
  have hf : l2 r (residual P o) ≤ M^2 * H.bulk b o.base +
      (8*M^2*δ) * (P.bulk (b+2) o.high + P.rate b o.base) := by
    refine (l2_weighted (sq_nonneg M) (by positivity : 0 ≤ 8*M^2*δ)
      (H.low_cont b o.base) hw (u := residual P o) fun t h' => ?_).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity)))
    rw [he]
    exact h t h'
  have hv : N.bulk b o.base ≤ M * (P.bulk (b+2) o.high + P.rate b o.base) := by
    refine (l2_mul hw hp.le (u := down b o.base ∘ N.val) fun t h' => ?_).trans
      (mul_le_mul_of_nonneg_left hl hp.le)
    rw [he]
    refine (hn t h').trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    unfold W
    rw [← mul_assoc,add_comm]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hc) le_rfl
  have ha := P.top_nonneg hr.le (b+1) o.trace
  have hu := add_nonneg (P.bulk_nonneg (b+2) o.high) (P.rate_nonneg b o.base)
  have hu' : P.top (b+1) o.trace + (P.bulk (b+2) o.high + P.rate b o.base) ≤
      24 * M^2 * H.bulk b o.base := by
    linarith only [heat P o hr ht hz,hf,ha,mul_le_mul_of_nonneg_right hx hu]
  unfold cost
  linarith only [hu',mul_le_mul_of_nonneg_left hu' hp.le,hv,
    mul_nonneg hp.le ha,P.rate_nonneg b o.base]

end Curvature.Initial.StripParabolic
