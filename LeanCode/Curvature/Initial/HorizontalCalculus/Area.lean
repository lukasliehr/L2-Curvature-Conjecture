import Curvature.Initial.HorizontalCalculus.Chart
import Curvature.Initial.HorizontalDerivatives.Weak

/-!
# Bilinear tests in area and in plane coordinates

The conversion from a geometric test to a compact chart test
multiplies by the actual area density. Its inverse is controlled
at the same orders, including the dual endpoint 3/2.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open HorizontalDerivatives (areaTest)
open IncomingMultipliers (embed)

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s)

theorem area_apply (φ : CompactTest) (y : Plane) :
    areaTest h φ y = (F.rho g w s y : ℂ) * φ y := rfl

theorem area_norm {b : ℝ} (hb : |b| ≤ 3/2) (φ : CompactTest) :
    ‖testMap b (areaTest h φ)‖ ≤ C * ‖testMap b φ‖ ∧
    ‖testMap b φ‖ ≤ C * ‖testMap b (areaTest h φ)‖ := by
  obtain ⟨A⟩ := h.weight.2 b hb
  obtain ⟨B⟩ := h.reciprocal.2 b hb
  have he : testMap b (areaTest h φ) = A.op (testMap b φ) :=
    (PlanarMultipliers.core_rep b (areaTest h φ)).unique (A.test φ)
  refine ⟨he.symm ▸ A.estimate _,?_⟩
  have hf : testMap b φ = B.op (testMap b (areaTest h φ)) := by
    refine Represents.unique (PlanarMultipliers.core_rep _ _) ?_
    have he' : (fun y => embed (fun z => (F.rho g w s z)⁻¹) y * areaTest h φ y) = ⇑φ := by
      funext y
      rw [area_apply,embed,Complex.ofReal_inv,inv_mul_cancel_left₀]
      exact Complex.ofReal_ne_zero.mpr ((show (0:ℝ) < 1/2 by norm_num).trans_le (h.density y).1).ne'
    exact he' ▸ B.test (areaTest h φ)
  exact (congrArg norm hf).trans_le (B.estimate _)

end Curvature.Initial.HorizontalCalculus
