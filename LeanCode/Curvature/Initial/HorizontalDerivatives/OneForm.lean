import Curvature.Initial.HorizontalDerivatives.Extension
import Curvature.Initial.HorizontalCalculus.Musical

/-!
# Tangential one-forms

Raise the ambient covector index with the inverse metric in the
same Cartesian chart. This is a bounded operation even at negative
orders. For a tangent input its output belongs to the completed
tangent space on which divergence was defined.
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

open ForcedStrip.Leaf (vectorPart tangentSpace)
variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)

variable {b : ℝ} (hb : |b| ≤ 3/2)

open HorizontalCalculus.Musical (dual dual_part)

def covector (V : CVec) (L : ℂ →L[ℝ] ℝ) (x : Ambient) : Ambient →L[ℝ] ℝ :=
  innerSL ℝ (vectorPart L V x)

include h in
theorem sharp_eq (V : CVec) (L : ℂ →L[ℝ] ℝ) (x : Ambient) :
    vectorPart L (dual g V) x = (form (g x)).inverse (covector V L x) := by
  have hp := RicciCoordinates.form_invertible (h.metric x).det_pos.ne'
  apply hp.injective
  rw [hp.self_apply_inverse,dual_part]
  apply ContinuousLinearMap.ext
  intro v
  rw [RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp (h.metric x).isHermitian),
    Parabolic.Graph.form_inner,← euclideanOperator_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.metric x).det_pos.ne'),
    euclideanOperator_one,real_inner_comm]
  rfl

def sharpOp : Row (Fin 3) b →L[ℂ] Row (Fin 3) b :=
  (HorizontalCalculus.Musical.raise h hb).choose

theorem sharp_bound (z : Row (Fin 3) b) :
    rowSize (sharpOp h hb z) ≤ ENNReal.ofReal (3*C) * rowSize z :=
  (HorizontalCalculus.Musical.raise h hb).choose_spec.1 z

theorem sharp_rep {V : CVec} (hv : SmoothRow F w s V)
    {z : Row (Fin 3) b} (hz : RepresentsC F w s V z) :
    RepresentsC F w s (dual g V) (sharpOp h hb z) :=
  (HorizontalCalculus.Musical.raise h hb).choose_spec.2 V hv z hz

include h in
theorem sharp_smooth {V : CVec} (hv : SmoothRow F w s V) :
    SmoothRow F w s (dual g V) := by
  intro i x hx
  choose O u ho hm hu he using fun j => hv j x hx
  have hi := Parabolic.Graph.inverse_smooth h.smooth h.metric
  refine ⟨⋂ j, O j,dual g u i,isOpen_iInter_of_finite ho,mem_iInter.mpr hm,?_,?_⟩
  · exact ContDiffOn.sum fun j _ =>
      ((Complex.ofRealCLM.contDiff.comp ((RicciCoordinates.coord i j).contDiff.comp hi)).contDiffOn.mul
        ((hu j).mono (iInter_subset O j)))
  intro y hy
  exact Finset.sum_congr rfl fun j _ => congrArg (((g y)⁻¹ i j : ℂ) * ·)
    (he j ⟨mem_iInter.mp hy.1 j,hy.2⟩)

theorem sharp_tangent {V : CVec} (hv : SmoothRow F w s V) (ht : Tangent F w s (dual g V))
    {z : Row (Fin 3) b} (hz : RepresentsC F w s V z) :
    sharpOp h hb z ∈ tangentSpace F w s b :=
  tangent_smooth_mem h hb (sharp_smooth h hv) ht (sharp_rep h hb hv hz)

def cotangentSpace : Submodule ℂ (Row (Fin 3) b) :=
  (tangentSpace F w s b).comap (sharpOp h hb).toLinearMap

def formDiv (hb : b ∈ Icc (-1/2:ℝ) (3/2)) :
    cotangentSpace h (input_order hb) →L[ℂ] Horizontal (b-1) :=
  divOp h hb ∘L sharpOp h (input_order hb) ∘L (cotangentSpace h (input_order hb)).subtypeL

theorem formDiv_bound (hb : b ∈ Icc (-1/2:ℝ) (3/2)) (z : cotangentSpace h (input_order hb)) :
    ‖formDiv h hb z‖ₑ ≤ ENNReal.ofReal (divergenceCost C * (3*C)) * rowSize z.val := by
  have hp := zero_le_one.trans h.one
  have hc : 0 ≤ divergenceCost C := by unfold divergenceCost; positivity
  rw [ENNReal.ofReal_mul hc,mul_assoc]
  exact (div_bound h hb (sharpOp h (input_order hb) z.val)).trans (mul_le_mul_right (sharp_bound h (input_order hb) z.val) _)

theorem formDiv_rep (hb : b ∈ Icc (-1/2:ℝ) (3/2)) {V : CVec} (hv : SmoothRow F w s V)
    (ht : Tangent F w s (dual g V)) (z : cotangentSpace h (input_order hb))
    (hz : RepresentsC F w s V z.val) :
    Represents (pull F w s (ForcedStrip.Leaf.divergence F g w (dual g V))) (formDiv h hb z) :=
  div_rep h hb (sharp_smooth h hv) ht (sharp_rep h (input_order hb) hv hz)

end Curvature.Initial.HorizontalDerivatives
