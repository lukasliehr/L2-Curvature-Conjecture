import Curvature.Initial.CapSupply.Increment
import Curvature.Initial.CapSupply.Freeze
import Curvature.Initial.CapSupply.Constant

/-!
# Scalar cap bound at the unitary normalization

Lemma 62.11, `st:initial-dd:near-supply:cap` (2). The bound is
linear in the assigned size, without dividing by the size.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapSupply
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport band cap width extended)
open Bounds (D Bounded)
open Inversion (Seed Amplitude)
open Differentiate (unit normalization)
open Optical.NormalData (plus)
open PacketInput (Parameters Input)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


def scalarCost (P : Parameters) (B c : ℝ) :=
  max 1 (constantCost P B c + constantCost P B c + coCost B c * incrementCost c)

theorem scalarCost_one (P : Parameters) (B c : ℝ) : 1 ≤ scalarCost P B c := le_max_left ..

variable {P : Parameters} {ε B c Λ : ℝ} (I : Input P ε)
    (hB : 2 ≤ B) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hh : c * (width hΛ).val ≤ 1/4)
    {ν : Sphere} {f : D} (hf : f ∈ band Λ B)
    (hs : AngleSupport f (cap ν (c * (width hΛ).val)))


include hB hc hh hf hs in
theorem scalar_bound {b₀ : Sphere → ℂ} {r : Amplitude} {V : ℝ} (H : Symbol b₀ r V) :
    eLpNorm (I.phase.T plus H.bounded f) 2 I.geometry.volumeG ≤
      ENNReal.ofReal (scalarCost P B c * V) * ‖f.val‖ₑ := by
  obtain ⟨g,hg,hg',he,hn⟩ := H.background_input hf hs
  have ha := (constant_bound I hB hc hΛ hh hg hg').trans (mul_le_mul_right hn _)
  have hb := (frozen_term I H ν (f := f)).trans
    (mul_le_mul_right (constant_bound I hB hc hΛ hh hf hs) _)
  have hd := error_bound I hc hΛ hh hf hs H
  have hm := (I.phase.M_continuous plus g).aestronglyMeasurable (μ := I.geometry.volumeG)
  have hm' := ((H.frozen_borel ν).mul (I.phase.M_continuous plus f).measurable).aestronglyMeasurable
    (μ := I.geometry.volumeG)
  have hp := (I.phase.T_borel plus (H.error_bounded ν) f).aestronglyMeasurable
    (μ := I.geometry.volumeG)
  rw [split I H ν he]
  refine (eLpNorm_add_le (hm.add hm') hp (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    ((add_le_add ((eLpNorm_add_le hm hm' (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      (add_le_add ha hb)) hd).trans ?_)
  have hK := constantCost_nonneg P hB hc
  have hG := zero_le_one.trans (coCost_one B c)
  have hR := incrementCost_nonneg hc
  have hV := H.nonneg
  rw [← mul_assoc,← mul_assoc,← add_mul,← add_mul,← ENNReal.ofReal_mul hK,
    ← ENNReal.ofReal_mul hV,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply mul_le_mul_left _ _
  apply ENNReal.ofReal_le_ofReal
  rw [mul_comm V,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hV

end Curvature.Initial.CapSupply
