import Curvature.LowReference.ExportGeometry.Isometry
import Curvature.LowReference.ExportGeometry.Statement
import Curvature.LowReference.Normal.Result
import Curvature.Strategy.Framed.Estimates.Critical

/-!
# The leaves of the export in the labels

For `st:fd180-6:geometry`. In the labels the leaf of the export at `τ` is the leaf `{qτ} × ℝ³` of
the framed product, with the same metric and lapse and with q times the second form. Hence the
norms of the second form, of the lapse and of the Ricci tensor on the fibre are those of the
framed product at `qτ`, and the labels preserve the leaf measures.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.ExportGeometry

open Green.LogLapse (R)
open Harmonic (X volumeMeasure)
open Optical.Lapse (Framed)
open Optical.Lapse.Framed (sliceSup)
open Registration (UnitSlab)
open ReferenceLapse (tensorH1)

local notation "S₃" => 𝓘(ℝ,X)

universe u

section Fibre

variable {terminal : Bool} (U : UnitSlab.{u} terminal) (s : U.J)

/-- The fibres of a unit slab have a countable base. -/
theorem fibre_countable : SecondCountableTopology (U.Slice s) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

attribute [local instance] fibre_countable

theorem ricci_point (p : U.Slice s) : (U.slab.maximal_vacuum s).ricciLength p =
    (U.slab.level s).spatial.tensorNorm ((U.slab.level s).spatial.ricciJetTensor 0 p) := by
  have h := congrFun (U.slab.maximal_vacuum s).ricci_zeroth p
  rw [DivCurl.MaximalVacuum.ricciLength,← h]
  rfl

theorem ricci_eq : U.ricciSize s = eLpNorm (fun p : U.Slice s =>
    (U.slab.level s).spatial.tensorNorm ((U.slab.level s).spatial.ricciJetTensor 0 p)) 2
      (volumeMeasure (U.slab.level s).spatial) := by
  have h : (U.slab.maximal_vacuum s).ricciLength = fun p : U.Slice s =>
    (U.slab.level s).spatial.tensorNorm ((U.slab.level s).spatial.ricciJetTensor 0 p) :=
    funext (ricci_point U s)
  rw [UnitSlab.ricciSize,h]
  rfl

theorem hessian_eq : U.lapseHessian s = eLpNorm (fun p : U.Slice s =>
    (U.slab.level s).spatial.tensorNorm (Tensor.hessian Initial.basis
      (U.slab.level s).spatial.toSmoothMetric (U.n ∘ U.j s) p)) 2
      (volumeMeasure (U.slab.level s).spatial) := rfl

theorem second_eq : U.kH1 s = tensorH1 (U.slab.level s).spatial (Tensor.ofFormField (U.k s)) := rfl

theorem second_regular : Tensor.RegularOn Initial.basis ∞ (Tensor.ofFormField (U.k s)) univ :=
  (U.slab.maximal_vacuum s).k_smooth Initial.basis

/-- The lapse is smooth on every fibre. -/
theorem lapse_fibre : ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ (U.n ∘ U.j s) :=
  (Coarea.scalar_contMDiff (U.C.metric.smooth_lapse U.C.clock U.C.timelike)).comp
    (U.slab.level s).smooth

end Fibre

attribute [local instance] fibre_countable

/-- The fibre of a unit slab at s is in the labels the leaf `{t} × ℝ³` of a framed product, and its
second form is `q = ±1` times the one of the product. -/
structure LeafMatch {terminal : Bool} (U : UnitSlab.{u} terminal) (s : U.J) {a : ℝ} (B : Framed a)
    (t q : ℝ) : Prop where
  time : t ∈ Icc 0 a
  sign : |q| = 1
  metric : inducedField S₃ S₃ (U.label s) (U.γ s) = B.leafMetric t
  second : inducedField S₃ S₃ (U.label s) (U.k s) = q • framedSecond B t
  lapse : ∀ x, U.n (U.label s x).val = B.n (t,x)

namespace LeafMatch

variable {terminal : Bool} {U : UnitSlab.{u} terminal} {s : U.J} {a : ℝ} {B : Framed a} {t q : ℝ}
    (h : LeafMatch U s B t q)
include h

/-- The labels preserve the leaf measures. -/
theorem measure : MeasurePreserving (U.label s) (volumeMeasure (B.leaf_riemannian h.time))
    (volumeMeasure (U.slab.level s).spatial) :=
  measure_image (U.label s) (B.leaf_riemannian h.time) (U.slab.level s).spatial h.metric

/-- A norm on the fibre in the labels. -/
theorem norm (f : U.Slice s → ℝ) (p : ℝ≥0∞) :
    eLpNorm f p (volumeMeasure (U.slab.level s).spatial) =
      eLpNorm (fun x => f (U.label s x)) p (volumeMeasure (B.leaf_riemannian h.time)) :=
  scalar_image (U.label s) (B.leaf_riemannian h.time) (U.slab.level s).spatial h.metric f p

theorem lapse_labels : (U.n ∘ U.j s) ∘ U.label s = fun x => B.n (t,x) := funext h.lapse

/-- The size of the Ricci tensor. -/
theorem ricci : U.ricciSize s =
    eLpNorm (R (B.leaf_riemannian h.time)) 2 (volumeMeasure (B.leaf_riemannian h.time)) :=
  (ricci_eq U s).trans (ricci_image (U.label s) (B.leaf_riemannian h.time)
    (U.slab.level s).spatial h.metric 2)

/-- The size of the Hessian of the lapse. -/
theorem hessian : U.lapseHessian s = B.sliceNorm (B.hessianLength B.n) 2 t := by
  rw [B.sliceNorm_eq h.time,hessian_eq,hessian_image (U.label s) (B.leaf_riemannian h.time)
    (U.slab.level s).spatial h.metric (lapse_fibre U s) 2,h.lapse_labels]
  rfl

/-- The length of the differential of the lapse. -/
theorem gradient (x : X) : (U.slab.level s).spatial.tensorNorm ((Tensor.oneFormEquiv _).symm
    (mvfderiv S₃ (U.n ∘ U.j s) (U.label s x)).toLinearMap) =
      B.gradientLength B.n t h.time x := by
  rw [covector_length (U.slab.level s).spatial (lapse_fibre U s),differential_image (U.label s)
    (B.leaf_riemannian h.time) (U.slab.level s).spatial h.metric (lapse_fibre U s),
    h.lapse_labels]
  rfl

/-- The norm `‖k‖_{H¹}` of the second form. -/
theorem second_size : U.kH1 s = tensorH1 (B.leaf_riemannian h.time) (B.leafK t) :=
  (second_eq U s).trans (second_image (U.label s) (B.leaf_riemannian h.time)
    (U.slab.level s).spatial h.metric h.sign h.second (second_regular U s))

end LeafMatch
end Curvature.LowReference.ExportGeometry
