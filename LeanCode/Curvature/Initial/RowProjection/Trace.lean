import Curvature.Initial.RowProjection.Variation

/-!
# Frozen projected-gradient increments on the first cap

Combine the small second norm of the difference with its uniform
H¹ estimate before applying (G6). The estimate keeps the square
root of the cap scale and does not divide by the symbol size.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowProjection
open Angular (Sphere Space planeAt)
open AngularChain (d)
open CapArea (frame)
open Sobolev (Gradient axis classicalGradient)
open StructuredSymbol (Pair)
open DiagonalCaps (Geometry H1real)
open RowFields (lower upper unit projection axis_le grad_pair)
open ForcedStrip.Low (symbolLength symbols)
open ForcedStrip.VectorTrace.Elliptic (form_le)
open SelectedCartesian (sum3 on_axes)
open Double (Metric Phase)
local notation "J" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

def common (C c : ℝ) := max (π/2 * angleCost C * c) (4 * spatialCost C)
def cost (C T c : ℝ) := 2 * (T * common C c)

theorem common_nonneg {C : ℝ} (hc : 1 ≤ C) (c : ℝ) : 0 ≤ common C c :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (spatialCost_nonneg (zero_le_one.trans hc))).trans
    (le_max_right ..)

theorem cost_nonneg {C T : ℝ} (hc : 1 ≤ C) (ht : 0 < T) (c : ℝ) : 0 ≤ cost C T c :=
  mul_nonneg (by norm_num) (mul_nonneg ht.le (common_nonneg hc c))

theorem difference {f g : Space → ℝ} {a : ℝ}
    (hf : RowForms.Bound f a) (hg : RowForms.Bound g a) :
    RowForms.Bound (f-g) (2*a) := by
  refine ⟨hf.smooth.sub hg.smooth,hf.compact.sub hg.compact,mul_nonneg (by norm_num) hf.nonneg,?_,?_⟩
  · rw [two_mul,ENNReal.ofReal_add hf.nonneg hf.nonneg]
    exact (eLpNorm_sub_le hf.smooth.continuous.aestronglyMeasurable
      hg.smooth.continuous.aestronglyMeasurable (by norm_num)).trans (add_le_add hf.value hg.value)
  rw [RowForms.partial_sub hf.smooth hg.smooth,two_mul,ENNReal.ofReal_add hf.nonneg hf.nonneg]
  exact (eLpNorm_sub_le (Cap.gradient_smooth hf.smooth).continuous.aestronglyMeasurable
    (Cap.gradient_smooth hg.smooth).continuous.aestronglyMeasurable (by norm_num)).trans
      (add_le_add hf.gradient hg.gradient)

theorem interpolate {a t c : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hc : 0 ≤ c) :
    ENNReal.ofReal c * ENNReal.ofReal (a*t)^(1/2:ℝ) * ENNReal.ofReal a^(1/2:ℝ) =
      ENNReal.ofReal (c*a*√t) := by
  rw [ENNReal.ofReal_mul ha,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),mul_assoc,
    mul_right_comm (ENNReal.ofReal a ^ (1/2:ℝ)),← ENNReal.rpow_add_of_nonneg _ _
      (by norm_num) (by norm_num),show (1:ℝ)/2 + 1/2 = 1 by norm_num,ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg ht (by norm_num),← Real.sqrt_eq_rpow,← mul_assoc,
    ← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (mul_nonneg hc ha)]

variable {P : Pair} {u : Space × Sphere → ℝ} {W : ℝ}
    (h : Family P u W) (q : Probe P)
local notation "ν" => P.pair.left.center
local notation "s" => P.caps.scale
local notation "K" => common P.C₁ P.caps.c

include h in
theorem Family.trace {w : Sphere} (hw : w ∈ P.pair.left.cap) :
    P.G.traceSup w (component P q w (slice u w) - component P q ν (slice u ν)) ≤
      ENNReal.ofReal (P.Ctr * K * W * √s) := by
  have hn := common_nonneg P.C₁_ge P.caps.c
  have ht := P.caps.scale_pos
  have he := h.nonneg
  have hc := (P.caps.mem_cap ν w).mp hw
  have hb := difference (h.bound q w) (h.bound q ν)
  have h₁ := (h.increment q w hc).trans (ENNReal.ofReal_le_ofReal (show
      π/2 * (angleCost P.C₁ * W) * (P.caps.c * s) ≤ K * W * s from
        le_trans (le_of_eq (by ring))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (show π/2 * angleCost P.C₁ * P.caps.c ≤ K from le_max_left ..) he) ht.le)))
  have h₂ := hb.h1.trans (ENNReal.ofReal_le_ofReal (show 2 * (2 * (spatialCost P.C₁ * W)) ≤ K * W from
    le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (show 4 * spatialCost P.C₁ ≤ K from le_max_right ..) he)))
  refine (RowForms.trace P w (hb.smooth.of_le (by simp)) hb.compact).trans
    ((mul_le_mul' (mul_le_mul_right (ENNReal.rpow_le_rpow h₁ (by norm_num)) _)
      (ENNReal.rpow_le_rpow h₂ (by norm_num))).trans_eq ?_)
  rw [interpolate (by positivity) ht.le P.g6.positive.le,mul_assoc P.Ctr K W]

end Curvature.Initial.RowProjection
