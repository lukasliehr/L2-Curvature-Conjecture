import Curvature.Optical.Bootstrap.GraphPair.Variation.Operator
import Curvature.Optical.Bootstrap.GraphPair.Inverse

/-!
# Quadratic bulk control of the first variation

Step 2 of `st:fd113-1:graph-pair`. For the derivative term take the
time norm of the H¹ input. In the rotation term take the time norm
of the torsion source and the uniform fourth norm of the input.
This avoids any quantitative supremum of the source.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁)
open Sobolev (Hs)
open Heat (Profiles)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Variation (strainTerm torsionTerm strain strainCost torsion input)

variable {C : Cutoff} {p : Profiles} {K₀ h η s G B L : ℝ} (A : SmallFace C p K₀ h η s)
    (N : ∀ t, Massive.Graph.Models block₁ (A.family.slice t) G)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

local instance : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1:ℝ≥0∞) ≤ 4/3) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num),one_mul]; norm_num⟩

def variationCost (K₀ G B L : ℝ) :=
  ‖strainTerm‖ * strainCost K₀ * (2*G) * |B| +
    ‖torsionTerm‖ * |L| * |2*GraphSource.torsionCost K₀|

theorem variationCost_nonneg (K₀ : ℝ) (hG : 1 ≤ G) (B L : ℝ) :
    0 ≤ variationCost K₀ G B L := by
  have hk := Variation.strainCost_nonneg K₀
  unfold variationCost
  positivity

private theorem weighted_bulk {V W Z : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup Z]
    {v : Time s → V} {w : Time s → W} {z : Time s → Z}
    (hv : Continuous v) (hw : Continuous w)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hz : ∀ t, ‖z t‖ ≤ c * ‖v t‖ + d * ‖w t‖) :
    eLpNorm z 2 (intervalMeasure s) ≤
      ENNReal.ofReal c * eLpNorm v 2 (intervalMeasure s) +
      ENNReal.ofReal d * eLpNorm w 2 (intervalMeasure s) := by
  let a t := c * ‖v t‖
  let b t := d * ‖w t‖
  have ha : Continuous a := hv.norm.const_mul c
  have hb : Continuous b := hw.norm.const_mul d
  refine le_trans (eLpNorm_mono (g := a+b) fun t => (hz t).trans (Real.le_norm_self _))
    ((eLpNorm_add_le ha.aestronglyMeasurable hb.aestronglyMeasurable
      (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add ?_ ?_))
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun t =>
      (Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg (v t)))).le) 2
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun t =>
    (Real.norm_of_nonneg (mul_nonneg hd (norm_nonneg (w t)))).le) 2

private theorem weighted_point (hG : 1 ≤ G) (t : Time s) (u : Hs 1 2 W₁)
    (hl : eLpNorm (Hs.physical zero_le_one u) 4 volume ≤ ENNReal.ofReal (L*η)) :
    ‖variation A N t u‖ ≤ ‖strainTerm‖ * (strainCost K₀ * η) * (2*G) * ‖u‖ +
      ‖torsionTerm‖ * (|L| * η) * ‖torsion A t‖ := by
  have hη := A.positive
  have hi : ‖input u‖ ≤ |L| * η := by
    rw [input,Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (hl.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self L) hη.le)))
  rw [mul_assoc _ (2*G) ‖u‖]
  refine (variation_le A N hG t u).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Variation.strain_bound A t) (norm_nonneg strainTerm)) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (norm_nonneg torsionTerm)) (norm_nonneg (torsion A t))

theorem variation_bulk (hG : 1 ≤ G) {u : Time s → Hs 1 2 W₁} (hu : Continuous u)
    (hb : eLpNorm u 2 (intervalMeasure s) ≤ ENNReal.ofReal (B*η))
    (hl : ∀ t, eLpNorm (Hs.physical zero_le_one (u t)) 4 volume ≤ ENNReal.ofReal (L*η)) :
    eLpNorm (fun t => variation A N t (u t)) 2 (intervalMeasure s) ≤
      ENNReal.ofReal (variationCost K₀ G B L * η^2) := by
  have hk := Variation.strainCost_nonneg K₀
  have hη := A.positive
  have ha (a : ℝ) : ENNReal.ofReal (a*η) ≤ ENNReal.ofReal (|a| * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self a) hη.le)
  refine (weighted_bulk (z := fun t => variation A N t (u t))
    (c := ‖strainTerm‖ * (strainCost K₀ * η) * (2*G)) (d := ‖torsionTerm‖ * (|L| * η))
    hu (Variation.torsion_continuous A) (by positivity) (by positivity)
    (fun t => weighted_point A N hG t (u t) (hl t))).trans ?_
  refine (add_le_add (mul_le_mul_right (hb.trans (ha B)) _)
    (mul_le_mul_right ((Variation.torsion_bulk A).trans (ha _)) _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),variationCost]
  congr 1
  ring

theorem U₁_variation (hG : 1 ≤ G) :
    eLpNorm (fun t => variation A N t (U₁ A N t)) 2 (intervalMeasure s) ≤
      ENNReal.ofReal (variationCost K₀ G (bulkCost K₀) (fourCost K₀) * η^2) :=
  variation_bulk A N hG (U₁_continuous A N) (U₁_bulk A N) (U₁_four A N)

end Curvature.Optical.Bootstrap.GraphPair
