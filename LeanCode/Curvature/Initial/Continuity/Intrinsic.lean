import Curvature.DivCurl.Components.Forms
import Curvature.Exterior.GreenLapse.Sobolev
import Curvature.Initial.Continuity.Frame
import Curvature.Optical.AngularGeometry.SlabChange
import Curvature.Optical.AngularGeometry.SlabSpace

/-!
# Intrinsic lengths of Cartesian matrix fields

The lengths of a matrix field and of its covariant derivative in the frame of the inverse square
root of the metric are the tensor lengths of the metric. The metric is a field of forms on `ℝ³`
with a given positive matrix of coefficients.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity

open Exterior.GreenLapse (chart)
open Harmonic (volumeMeasure)
open Parabolic.Graph (Field Ambient gradientLength metricGradient)
open RicciCoordinates (Mat form field)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ,Ambient)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {g T : BilinearField I Ambient} {G k : Field} {x : Ambient}

private def rootEquiv {A : Mat 3} (hA : A.PosDef) : Ambient ≃ₗ[ℝ] Ambient :=
  let Q := invRoot A
  let hQ := isUnit_iff_ne_zero.mpr (invRoot_pos hA).det_pos.ne'
  LinearEquiv.ofLinear (euclideanOperator Q).toLinearMap (euclideanOperator Q⁻¹).toLinearMap
    (by ext1 v; change euclideanOperator Q (euclideanOperator Q⁻¹ v) = v
        rw [← euclideanOperator_mul,Matrix.mul_nonsing_inv _ hQ,euclideanOperator_one])
    (by ext1 v; change euclideanOperator Q⁻¹ (euclideanOperator Q v) = v
        rw [← euclideanOperator_mul,Matrix.nonsing_inv_mul _ hQ,euclideanOperator_one])

/-- The frame of the inverse square root as a basis of the tangent space. -/
def tangentFrame (hG : (G x).PosDef) : Basis (Fin 3) ℝ (TangentSpace I x) :=
  (RicciCoordinates.basis 3).map (rootEquiv hG)

theorem tangentFrame_apply (hG : (G x).PosDef) (i : Fin 3) :
    (tangentFrame hG i : Ambient) = frame (G x) i := by
  rw [tangentFrame,Basis.map_apply,RicciCoordinates.basis_apply]
  rfl

theorem tangentFrame_ortho (hG : (G x).PosDef) (he : g x = form (G x)) :
    Observer.OrthoFrame (g x).toBilinForm (tangentFrame hG) := by
  intro i j
  change g x (tangentFrame hG i) (tangentFrame hG j) = _
  rw [he,tangentFrame_apply,tangentFrame_apply]
  refine (frame_pairing hG (axis i) (axis j)).trans ?_
  simp [axis,EuclideanSpace.inner_single_right,eq_comm]

variable (hg : IsRiemannian I g)

/-- The Riemannian volume has the density of the coefficients. -/
theorem volume_eq (he : ∀ y, g y = form (G y)) : volumeMeasure hg = dV G := by
  obtain rfl : g = Local.ambient G := funext he
  have h := Coarea.map_chart_volume b₀ hg chart
  change ((volumeMeasure hg).restrict univ).map id =
    (volume.restrict (univ : Set Ambient)).withDensity _ at h
  rw [Measure.restrict_univ,Measure.map_id,Measure.restrict_univ] at h
  rw [h,dV]
  apply congrArg (Measure.withDensity volume)
  funext y
  rw [Coarea.density_formula b₀ hg chart (mem_univ y),Local.ambient,
    Temporal.Interior.coefficients_refl]
  exact congrArg (fun A : Einstein.Mat 3 => ENNReal.ofReal (Real.sqrt A.det))
    (RicciCoordinates.gram_form (G y))

/-- The length of the differential of a function is the one of its metric gradient. -/
theorem differentialNorm_eq (hG : ∀ y, (G y).PosDef) (he : ∀ y, g y = form (G y))
    (u : Ambient → ℝ) : hg.differentialNorm u = gradientLength G u := by
  obtain rfl : g = Local.ambient G := funext he
  have h (y : Ambient) : gradient I (Local.ambient G) u y = metricGradient G u y := by
    apply (hg.toSmoothMetric.invertible y).injective
    apply ContinuousLinearMap.ext
    intro v
    rw [hg.toSmoothMetric.gradient_pairing,mvfderiv,mfderiv_eq_fderiv]
    exact (LapseCoefficients.musical (hG y) (fderiv ℝ u y) v).symm
  funext y
  rw [← Green.Acceleration.length_eq,h]
  rfl

/-- The length of a symmetric or general form. -/
theorem tensorNorm_eq (hG : (G x).PosDef) (he : g x = form (G x)) (ht : T x = form (k x)) :
    hg.tensorNorm (Tensor.ofFormField T x) = tensorLength G k x := by
  letI := tangent_finite I x
  have h := DivCurl.tensorNorm_block (L := hg.flat x)
    (fun i j => tangentFrame_ortho hG he i j) (Tensor.ofFormField T x)
  refine h.trans ?_
  rw [DivCurl.blockNorm,tensorLength,norm₂]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  refine congrArg (· ^ 2) ((DivCurl.tensorBlock_ofBilinear _ _ i j).trans ?_)
  change T x (tangentFrame hG i) (tangentFrame hG j) = _
  rw [ht,tangentFrame_apply,tangentFrame_apply]
  rfl

/-- The length of the covariant derivative of a form. -/
theorem derivativeNorm_eq (hG : (G x).PosDef) (he : ∀ y, g y = form (G y))
    (ht : ∀ y, T y = form (k y)) (hk : DifferentiableAt ℝ (field k) x) :
    hg.tensorNorm (Tensor.covariantDerivative Initial.basis hg.toSmoothMetric
      (Tensor.ofFormField T) x) = derivativeLength G k x := by
  letI := tangent_finite I x
  have h := DivCurl.tensorNorm_three (L := hg.flat x)
    (fun i j => tangentFrame_ortho hG (he x) i j) (Tensor.covariantDerivative Initial.basis
      hg.toSmoothMetric (Tensor.ofFormField T) x)
  refine h.trans ?_
  have hL (v : Ambient) : Tensor.modelDirection Ambient x v = v :=
    congrArg Prod.snd (Optical.AngularGeometry.NormalSlab.frame_preferred (E := Ambient)
      (M := Ambient) (0,x) (0,v))
  have hc (a : BilinearField I Ambient) (A : Field) (ha : ∀ y, a y = form (A y)) :
      Atlas.coefficients (chartAt Ambient x) a = field A :=
    funext fun y => (Optical.AngularGeometry.NormalSlab.coefficients_self a x y).trans (ha y)
  have h₁ := DivCurl.covariantDerivative_form (k := T) (p := x) Initial.basis hg.toSmoothMetric
    (by rw [hc T k ht]; exact hk) (tangentFrame hG)
  rw [DivCurl.threeNorm,derivativeLength,norm₃]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => congrArg (· ^ 2) ((h₁ i j l).trans ?_))
  simp only [hL,hc T k ht,hc g G he]
  change DivCurl.formD (field G) (field k) x (tangentFrame hG i) (tangentFrame hG j)
    (tangentFrame hG l) = _
  rw [DivCurl.formD_apply,Chart.formD_apply hk,tangentFrame_apply,tangentFrame_apply,
    tangentFrame_apply,sub_sub]

end Curvature.Initial.Continuity
