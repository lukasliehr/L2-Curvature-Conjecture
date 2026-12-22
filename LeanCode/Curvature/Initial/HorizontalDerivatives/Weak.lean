import Curvature.Initial.HorizontalDerivatives.Gradient
import Curvature.Initial.HorizontalDerivatives.Operator

/-!
# Bilinear testing of the horizontal differential operators

These identities hold directly for all Sobolev classes, including
the negative endpoints. The divergence test uses the induced area
density while the gradient test uses Cartesian measure.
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

open ForcedStrip.Norms (testProduct testProduct_apply)
open Sobolev.VectorDistribution (evaluate)
open Sobolev (testD)
variable {C ε d : ℝ} {g : Field} {F : Phase} {w : Sphere} {s : ℝ}
    (h : LeafData C ε d g F w s)

variable {b : ℝ}

def areaTest (φ : CompactTest) : CompactTest :=
  testProduct (embed (F.rho g w s)) (Complex.ofRealCLM.contDiff.comp h.weight.1) φ

theorem areaTest_bijective : Function.Bijective (areaTest h) :=
  ForcedStrip.Norms.testProduct_bijective _ (Complex.ofRealCLM.contDiff.comp h.weight.1) (fun y =>
    Complex.ofReal_ne_zero.mpr (by linarith [(h.density y).1] : F.rho g w s y ≠ 0))

theorem areaTest_eq {f : Scalar} {z : Horizontal b} (hz : Represents f z) (φ : CompactTest) :
    (complexInjection b z).val (areaTest h φ) = ∫ y, φ y * f y ∂F.chartArea g w s := by
  rw [complexInjection_apply,hz.action,Phase.chartArea,EntireGraph.chartArea,
    integral_withDensity_eq_integral_toReal_smul h.weight.1.continuous.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [areaTest,testProduct_apply,embed]
  rw [ENNReal.toReal_ofReal (by linarith [(h.density y).1] : 0 ≤ F.rho g w s y),
    Complex.real_smul,mul_assoc]

theorem divergence_test (hb : b ∈ Icc (-1/2:ℝ) (3/2)) (z : Row (Fin 3) b) (φ : CompactTest) :
    (complexInjection (b-1) (divOp h hb z)).val (areaTest h φ) =
      -∑ i, (complexInjection b (component F w b i z)).val (areaTest h (testD [axis i] φ)) := by
  have he : ContDiff ℝ (∞:ℕ∞ω) (embed (fun y => (F.rho g w s y)⁻¹)) :=
    Complex.ofRealCLM.contDiff.comp h.reciprocal.1
  have hi : testProduct _ he (areaTest h φ) = φ := by
    ext y
    have hu : (F.rho g w s y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (by linarith [(h.density y).1] : F.rho g w s y ≠ 0)
    rw [testProduct_apply,areaTest,testProduct_apply,embed,embed,Complex.ofReal_inv,
      inv_mul_cancel_left₀ hu]
  rw [divOp,ContinuousLinearMap.comp_apply,(reciprocal h hb).distribution he,hi,flux_eq]
  change evaluate (b-1) φ _ = _
  rw [map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Horizontal.FourierDerivative.distribution b i _ φ).trans (congrArg Neg.neg
    ((weight h hb).distribution (Complex.ofRealCLM.contDiff.comp h.weight.1) _ _))

include h in
theorem divergence_integral (hb : b ∈ Icc (-1/2:ℝ) (3/2))
    {V : CVec} (hv : SmoothRow F w s V) (ht : Tangent F w s V)
    {z : Row (Fin 3) b} (hz : RepresentsC F w s V z) (φ : CompactTest) :
    (∫ y, φ y * pull F w s (ForcedStrip.Leaf.divergence F g w V) y ∂F.chartArea g w s) =
      -∑ i, ∫ y, testD [axis i] φ y * horizontal F w s V i y ∂F.chartArea g w s := by
  rw [← areaTest_eq h (div_rep h hb hv ht hz),divergence_test]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => areaTest_eq h (component_rep hz i) _)

def gradientTest (hb : b ∈ Icc (-1/2:ℝ) 2) (i : Fin 3) (j k : Fin 2) (φ : CompactTest) :=
  testD [axis k] (testProduct _ (inverse_coeff h (gradient_order hb) j k).smooth
    (testProduct _ (lift_coeff h (gradient_order hb) i j).smooth φ))

theorem gradient_test (hb : b ∈ Icc (-1/2:ℝ) 2) (z : Horizontal b) (i : Fin 3) (φ : CompactTest) :
    (complexInjection (b-1) (gradOp h hb z i)).val φ =
      ∑ j : Fin 2, ∑ k : Fin 2, -(complexInjection b z).val (gradientTest h hb i j k φ) := by
  have ht := gradient_order hb
  let m := lift_coeff h ht i
  let n := inverse_coeff h ht
  change (complexInjection (b-1)
    (HorizontalCalculus.Rows.apply m (raiseRow h ht (differential b z)))).val φ = _
  rw [(HorizontalCalculus.Rows.acts m _).test (fun j => (m j).smooth) φ]
  refine Finset.sum_congr rfl fun j _ => ?_
  let ψ := testProduct _ (m j).smooth φ
  change (complexInjection (b-1)
    (HorizontalCalculus.Rows.apply (n j) (differential b z))).val ψ = _
  rw [(HorizontalCalculus.Rows.acts (n j) _).test (fun k => (n j k).smooth) ψ]
  exact Finset.sum_congr rfl fun k _ => Horizontal.FourierDerivative.distribution b k z _

end Curvature.Initial.HorizontalDerivatives
