import Curvature.Initial.HorizontalDerivatives.OneForm
import Curvature.Initial.HorizontalDerivatives.Hessian

/-!
# Leaf gradient, divergence and Hessian

Item (P3)(vi) of `st:fd062-2:products`. No angular regularity
is used. The operators act on the original Cartesian arrays
and agree with their distributional derivatives on compact
tests. The multiplier constants are uniform on the full
closed ranges of orders.
-/

open Filter MeasureTheory Set
open scoped Matrix
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalDerivatives
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box frame)
open RicciCoordinates (form field Mat)
open Sobolev (Hs axis sum_coord_axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize CompactTest Smooth SmoothRow CVec Tangent pull hRow hSize RepresentsC)
open ForcedStrip.Measurable (testMap dense)
open HorizontalCalculus (LeafData Coeff)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.Leaf (GradientExtension DivergenceExtension hessianSize)
open ForcedStrip.Norms (leafLp)

structure Result (CL : ℝ) (g : Field) (F : Phase) (w : Sphere) (s : ℝ) : Prop where
  gradient : ∀ ρ ∈ Icc (-1/2:ℝ) 2, GradientExtension F g w s CL ρ
  divergence : ∀ ρ ∈ Icc (-1/2:ℝ) (3/2), DivergenceExtension F g w s CL ρ
  divergence_classical : ∀ ρ ∈ Icc (-1/2:ℝ) (3/2),
    ∀ v : CVec, SmoothRow F w s v → Tangent F w s v → hRow F w s ρ v < ⊤ →
      hSize F w s (ρ-1) (ForcedStrip.Leaf.divergence F g w v) ≤
        ENNReal.ofReal CL * hRow F w s ρ v
  hessian : ∀ φ : Ambient → ℂ, Smooth F w s φ → hSize F w s 2 φ < ⊤ →
    leafLp F g w s 2 (hessianSize F g w φ) ≤ ENNReal.ofReal CL * hSize F w s 2 φ

def cost (C : ℝ) :=
  max 1 (max (gradientCost C) (max (divergenceCost C)
    (max (hessianCost C) (divergenceCost C * (3*C)))))

theorem cost_one (C : ℝ) : 1 ≤ cost C := le_max_left ..

variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)

include h in
theorem result {CL : ℝ} (hCL : cost C ≤ CL) : Result CL g F w s := by
  obtain ⟨_,hg,hd,hh,_⟩ : 1 ≤ CL ∧ gradientCost C ≤ CL ∧ divergenceCost C ≤ CL ∧
      hessianCost C ≤ CL ∧ divergenceCost C * (3*C) ≤ CL := by
    simpa only [cost,max_le_iff] using hCL
  exact ⟨fun _ hρ => gradient_extension h hρ hg,
    fun _ hρ => divergence_extension h hρ hd,
    fun _ hρ _ hv ht hf => divergence_classical h hρ hd hv ht hf,
    fun _ hφ hf => (hessian h hφ hf).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hh) _)⟩

end Curvature.Initial.HorizontalDerivatives
