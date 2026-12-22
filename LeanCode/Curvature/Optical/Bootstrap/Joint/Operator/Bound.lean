import Curvature.Optical.Bootstrap.Joint.Operator.Bound.Term
import Curvature.Optical.Bootstrap.Joint.Operator.Bound.Algebra

/-!
# A uniform small bound on the joint linear map

For step 4 of `st:fd112-2:mass`, keep the five linear terms in
their original order with their signs. The two rows have one
common constant, with the factor h + η outside it. Both estimates
use the same operator on the two product classes.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (Cutoff)
open Resolvent (Slab)
open Heat (Profiles)
open Response (termCost termCost_nonneg)

variable {C : Cutoff} {p : Profiles} {K₀ h η s B₁ B₂ : ℝ} (A : SmallFace C p K₀ h η s)
    {T : ShearMap s} {U : TorsionMap s}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 400000

private theorem scale_cost {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (m : ℝ≥0∞) :
    ENNReal.ofReal a * m + ENNReal.ofReal |k| * (ENNReal.ofReal b * m) =
      ENNReal.ofReal (a + k*b) * m := by
  rw [abs_of_nonneg hk,ENNReal.ofReal_add ha (mul_nonneg hk hb),ENNReal.ofReal_mul hk,
    add_mul,mul_assoc]

def traceResponseCost (b : ℝ) :=
  termCost Defect.contract 1 + 2 * termCost Trace.contract b

def massResponseCost (b : ℝ) :=
  termCost Mass.product 1 + 2 * termCost (innerSL ℝ (E := One)) 1 + 4 * termCost Mass.pairGrad b

def responseCost (K₀ B₁ B₂ : ℝ) :=
  max 1 (max (traceResponseCost B₁) (massResponseCost B₂) * Coefficients.cost K₀)

theorem responseCost_one (K₀ B₁ B₂ : ℝ) : 1 ≤ responseCost K₀ B₁ B₂ := le_max_left _ _

local notation "m" => ENNReal.ofReal (Coefficients.cost K₀ * (h+η))

theorem trace_response (ht : Resolvent.Bounded C s B₁ T) :
    Response C s (linearTrace A T) (ENNReal.ofReal (traceResponseCost B₁) * m) := by
  have h₀ := Response.single Defect.contract A.setting.time (Trace.D₀_smooth A)
    (Coefficients.D₀_M A) (Response.left_bounds C s)
  have hχ := Response.single Trace.contract A.setting.time (Coefficients.H_smooth A)
    (Coefficients.H_M A) (Response.left_map ht)
  have he := h₀.neg.sub (hχ.scale 2)
  rw [scale_cost (termCost_nonneg _ _) (termCost_nonneg _ _) (by norm_num)] at he
  exact he

theorem mass_response (hu : Resolvent.Bounded C s B₂ U) :
    Response C s (linearMass A U) (ENNReal.ofReal (massResponseCost B₂) * m) := by
  have hτ := Response.single Mass.product A.setting.time (Coefficients.nTau_smooth A)
    (Coefficients.nTau_M A) (Response.right_bounds C s)
  have hd := Response.single (innerSL ℝ (E := One)) A.setting.time
    (Coefficients.nZetaDiff_smooth A) (Coefficients.nZetaDiff_M A) (Response.left_bounds C s)
  have hζ := Response.single Mass.pairGrad A.setting.time (Coefficients.H_smooth A)
    (Coefficients.H_M A) (Response.right_map hu)
  have he := (hτ.neg.plus (hd.scale 2)).sub (hζ.scale 4)
  rw [scale_cost (termCost_nonneg _ _) (termCost_nonneg _ _) (by norm_num),
    scale_cost (add_nonneg (termCost_nonneg _ _) (mul_nonneg (by norm_num)
      (termCost_nonneg _ _))) (termCost_nonneg _ _) (by norm_num)] at he
  exact he

include A in
private theorem promote {a : ℝ} (ha : 0 ≤ a)
    (hle : a ≤ max (traceResponseCost B₁) (massResponseCost B₂)) :
    ENNReal.ofReal a * m ≤ ENNReal.ofReal (responseCost K₀ B₁ B₂ * (h+η)) := by
  rw [← ENNReal.ofReal_mul ha,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hle (Coefficients.cost_nonneg _)).trans (le_max_right _ _))
    (add_nonneg A.input.ray.1 A.positive.le))

theorem response (ht : Resolvent.Bounded C s B₁ T) (hu : Resolvent.Bounded C s B₂ U) :
    Response C s (linearTrace A T) (ENNReal.ofReal (responseCost K₀ B₁ B₂ * (h+η))) ∧
    Response C s (linearMass A U) (ENNReal.ofReal (responseCost K₀ B₁ B₂ * (h+η))) := by
  have hx : 0 ≤ traceResponseCost B₁ :=
    add_nonneg (termCost_nonneg _ _) (mul_nonneg zero_le_two (termCost_nonneg _ _))
  have hy : 0 ≤ massResponseCost B₂ :=
    add_nonneg (add_nonneg (termCost_nonneg _ _) (mul_nonneg zero_le_two (termCost_nonneg _ _)))
      (mul_nonneg (by norm_num) (termCost_nonneg _ _))
  exact ⟨(trace_response A ht).mono (promote A hx (le_max_left _ _)),
    (mass_response A hu).mono (promote A hy (le_max_right _ _))⟩

end Curvature.Optical.Bootstrap.Joint
