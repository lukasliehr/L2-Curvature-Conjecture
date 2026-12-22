import Curvature.Initial.NormalLapseEstimate.Basic
import Curvature.Initial.PrefixTilt.SecondBound
import Curvature.Initial.LapseBridge.Basic
import Curvature.Initial.Structure.NormalLapse.Estimate

/-!
# Ambient source norms on the open graph

Lemma 55.3 (`st:fd069-2:differentiated`). Contract each of the
three ambient source tensors in the orthonormal frame of the
rotated Cartesian metric. This identifies the geometric quantities
that occur in the pointwise identities with the norms of the
prepared input.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.NormalLapseEstimate
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength ricciLength Na)
open SpatialBounds (vLength DqLength D2aLength thetaSize partialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open GraphExtension (U plus)
open PrefixTilt.Model (level fr ortho fr_apply)
open LocalLevels.Data.NormalDerivatives (columns length_three tensor_length)
open Atlas

local notation "I" => 𝓘(ℝ,Ambient)
variable {b c : ℝ} {g k : Field} {f : Label → ℝ} {x : Ambient}
    (h : GraphExtension.Chart g k b c (plus f))
local notation "D" => level h
local notation "T" => Local.ambient k

theorem tensor_eq (_hx : x ∈ U c (plus f)) :
    (level h).metric.tensorNorm (Tensor.ofFormField T x) = tensorLength g k x := by
  rw [tensor_length D (ortho h x),← Real.sqrt_sq (LocalLevels.Data.NormalDerivatives.nonneg _),
    LocalLevels.Data.NormalDerivatives.square,Fintype.sum_prod_type]
  simp only [fr_apply]
  rfl

theorem derivative_eq (hx : x ∈ U c (plus f)) :
    (level h).metric.tensorNorm (Tensor.covariantDerivative (finBasis ℝ Ambient)
      (level h).metric.toSmoothMetric (Tensor.ofFormField T) x) = derivativeLength g k x := by
  have hd : DifferentiableAt ℝ (field k) x :=
    (contDiffOn_univ.mp (RicciCoordinates.field_regular h.prepared.tensor.contDiffOn)).differentiable
      (by simp) x
  rw [length_three D (ortho h x),← Real.sqrt_sq (LocalLevels.Data.NormalDerivatives.nonneg _),
    LocalLevels.Data.NormalDerivatives.square,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,columns,fr_apply,derivativeLength,Continuity.norm₃]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (fun r : ℝ => r^2) (PrefixTilt.Model.form_derivative h hx
    (B := T) hd (fun _ _ _ _ => rfl) _ _ _)

theorem ricci_apply (x v w : Ambient) :
    (level h).metric.ricciValue x v w = Chart.ricci (field g) x v w := by
  have ha : OpenPartialHomeomorph.refl Ambient ∈ maximalAtlas I ∞ Ambient :=
    chart_mem_maximalAtlas x
  have hx : x ∈ (OpenPartialHomeomorph.refl Ambient).source := trivial
  have hd (u : TangentSpace I x) : differential ha hx u = (u : Ambient) := by
    change mfderiv I I (id : Ambient → Ambient) x u = _
    rw [mfderiv_id]
    rfl
  have hR := Bochner.ricci_inChart (level h).metric.toSmoothMetric ha hx v w
  rw [hd,hd,Temporal.Interior.coefficients_refl] at hR
  exact hR

theorem ricci_eq (_hx : x ∈ U c (plus f)) :
    (level h).metric.tensorNorm ((level h).metric.ricciJetTensor 0 x) = ricciLength g x := by
  letI := tangent_finite I x
  have he (i j : Fin 3) : (level h).metric.flat x (fr h x i) (fr h x j) = if i = j then 1 else 0 :=
    ortho h x i j
  rw [IsRiemannian.tensorNorm,DivCurl.tensorNorm_block he,DivCurl.blockNorm,
    ricciLength,Continuity.norm₂]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [DivCurl.tensorBlock,Matrix.of_apply,Tensor.components_eq_evaluate,← Tensor.covariant_apply,
    SmoothMetric.ricciJetTensor,LinearEquiv.apply_symm_apply]
  change (level h).metric.ricciValue x (fr h x i) (fr h x j) ^ 2 = _
  rw [ricci_apply h,fr_apply,fr_apply]

end Curvature.Initial.NormalLapseEstimate
