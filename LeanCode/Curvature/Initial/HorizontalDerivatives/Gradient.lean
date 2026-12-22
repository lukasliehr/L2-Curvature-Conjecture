import Curvature.Initial.HorizontalDerivatives.Complex
import Curvature.Initial.HorizontalDerivatives.Matrix

/-!
# The scalar gradient on the full horizontal scale

Both metric factors act on the output order. This includes the
negative endpoint and avoids differentiating any coefficient.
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
open HorizontalCalculus (Mult Scalar row_eq total total_nonneg)
open ForcedStrip.Leaf (Charts Acts)
open Horizontal.FourierDerivative (derivative part)
open IncomingMultipliers (embed)

open ForcedStrip.Leaf (GradientExtension)

def gradientCost (C : ℝ) := (3*C)*(2*C)*2

theorem gradient_order {b : ℝ} (hb : b ∈ Icc (-1/2:ℝ) 2) : |b-1| ≤ 3/2 :=
  abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩

variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)

variable {b : ℝ} (hb : b ∈ Icc (-1/2:ℝ) 2)

def gradOp : Horizontal b →L[ℂ] Row (Fin 3) (b-1) :=
  liftRow h (gradient_order hb) ∘L raiseRow h (gradient_order hb) ∘L differential b

theorem grad_bound (z : Horizontal b) :
    rowSize (gradOp h hb z) ≤ ENNReal.ofReal (gradientCost C) * ‖z‖ₑ := by
  have hc := zero_le_one.trans h.one
  refine (lift_bound h (gradient_order hb) _).trans ?_
  refine (mul_le_mul_right ((raise_bound h (gradient_order hb) _).trans
    (mul_le_mul_right (differential_bound z) _)) _).trans_eq ?_
  rw [gradientCost,ENNReal.ofReal_mul (by positivity : 0 ≤ (3*C)*(2*C)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 3*C),ENNReal.ofReal_ofNat]
  ring

theorem grad_rep {φ : Ambient → ℂ} (hφ : Smooth F w s φ) (z : Horizontal b)
    (hz : Represents (pull F w s φ) z) :
    RepresentsC F w s (ForcedStrip.Leaf.gradient F g w φ) (gradOp h hb z) := by
  have ht := differential_charts (pull_smooth h.time hφ) hz
  have hr := lift_charts h (gradient_order hb) (raise_charts h (gradient_order hb) ht)
  intro i
  rw [funext fun y => gradient_formula h hφ y i]
  exact hr.2 i

include h hb in
theorem gradient_extension {CL : ℝ} (hc : gradientCost C ≤ CL) :
    GradientExtension F g w s CL b :=
  ⟨gradOp h hb,fun z => (grad_bound h hb z).trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal hc) _),fun _ hφ z hz => grad_rep h hb hφ z hz⟩

include h hb in
theorem gradient_classical {φ : Ambient → ℂ} (hφ : Smooth F w s φ)
    (hf : hSize F w s b φ < ⊤) :
    hRow F w s (b-1) (ForcedStrip.Leaf.gradient F g w φ) ≤
      ENNReal.ofReal (gradientCost C) * hSize F w s b φ := by
  obtain ⟨z,hz⟩ := ForcedStrip.Norms.finite_iff.mp hf.ne
  rw [ForcedStrip.Leaf.hRow_eq F w s (grad_rep h hb hφ z hz),hSize,hz.size_eq]
  exact grad_bound h hb z

end Curvature.Initial.HorizontalDerivatives
