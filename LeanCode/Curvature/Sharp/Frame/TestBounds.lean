import Curvature.Sharp.Frame.TestBounds.Compare

/-!
# Both order-one estimates for test fields

For `sc:sharp:frame-comparison` (ii) absorb the mixed term by
a square, without dividing by the function or gradient norm.
The same constant bounds reading the frame in both directions
and requires no hypothesis on the derivatives of the density.
-/

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis Hs Gradient Complexified classicalGradient)
open Sobolev.Complexified (embed)
open PlaneSobolev (C)
variable {K : ℝ} {r : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 550000

private theorem absorb {u v x y z w D : ℝ} (hK : 1 ≤ K)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (he : u ^ 2 = z ^ 2 + x ^ 2) (he' : v ^ 2 = w ^ 2 + y ^ 2)
    (ha : z ≤ K*w) (hb : w ≤ K*z)
    (hc : x ≤ K*y + D * √(z*x)) (hd : y ≤ K*(x + D * √(z*x))) :
    u ≤ K*(4+D^2)*v ∧ v ≤ K*(4+D^2)*u := by
  have ha₀ : 0 ≤ K := zero_le_one.trans hK
  have hx' : x ≤ u := le_of_sq_le_sq (by rw [he]; exact le_add_of_nonneg_left (sq_nonneg _)) hu
  have hz' : z ≤ u := le_of_sq_le_sq (by rw [he]; exact le_add_of_nonneg_right (sq_nonneg _)) hu
  have hy' : y ≤ v := le_of_sq_le_sq (by rw [he']; exact le_add_of_nonneg_left (sq_nonneg _)) hv
  have hw' : w ≤ v := le_of_sq_le_sq (by rw [he']; exact le_add_of_nonneg_right (sq_nonneg _)) hv
  have hu' : u ≤ z+x := le_of_sq_le_sq (by rw [he]; nlinarith) (add_nonneg hz hx)
  have hv' : v ≤ w+y := le_of_sq_le_sq (by rw [he']; nlinarith) (add_nonneg hw hy)
  have hm : 2 * (D * √(z*x)) ≤ x + D^2*z := by
    rw [Real.sqrt_mul hz]
    nlinarith only [sq_nonneg (√x - D * √z),Real.sq_sqrt hx,
      congrArg (D^2 * ·) (Real.sq_sqrt hz)]
  have he₁ : z ≤ K*v := ha.trans (mul_le_mul_of_nonneg_left hw' ha₀)
  have he₂ : x ≤ 2*K*v + D^2*(K*v) := by
    linarith only [hm,hc,mul_le_mul_of_nonneg_left hy' ha₀,
      mul_le_mul_of_nonneg_left he₁ (sq_nonneg D)]
  have he₃ : x + D*√(z*x) ≤ (3+D^2)*u := by
    linarith only [hm,hx',hu,mul_le_mul_of_nonneg_left hz' (sq_nonneg D),
      mul_nonneg (sq_nonneg D) hu]
  constructor
  · linarith only [hu',he₁,he₂,mul_nonneg ha₀ hv]
  · linarith only [hv',hb,hd,mul_le_mul_of_nonneg_left hz' ha₀,mul_le_mul_of_nonneg_left he₃ ha₀]

namespace Leaf
variable (L : Leaf K)

theorem test_bounds {f : X → ListSpace r} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    {u : Hs.realSpace 1 2 (ListSpace r)} (hu : ⇑(Hs.realPhysical zero_le_one u) =ᵐ[volume] f) :
    ‖u‖ ≤ orderOne K r * L.testNorm f ∧ L.testNorm f ≤ orderOne K r * ‖u‖ := by
  rw [orderOne,abs_of_pos L.P.pos]
  have hv := L.value_estimate (show MemLp f 2 volume from hf.continuous.memLp_of_hasCompactSupport hk)
  have hg := L.gradient_estimate hf hk hu
  have he := (euclidean_norms hf hk hu).1
  have he' : L.testNorm f ^ 2 =
      (eLpNorm f 2 L.P.μ).toReal ^ 2 + (eLpNorm (L.gradLength f) 2 L.P.μ).toReal ^ 2 :=
    Real.sq_sqrt (by positivity)
  exact absorb L.P.one_le (norm_nonneg _) (Real.sqrt_nonneg _)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    he he' hv.1 hv.2 hg.1 hg.2

end Leaf
end Curvature.Sharp.Frame
