import Curvature.Dispersive.Rays.Datum
import Curvature.Measure.Coarea.Signed
import Curvature.Strategy.Framed.Product

/-!
# Scalars on a framed product

For `st:fm152-1:provisional-data`. A scalar on the closed slab has the normal derivative
`n⁻¹∂_t` and the slice gradient of its restrictions to the slices, in the intrinsic sense on
`[0,S] × ℝ³` with its two caps. The slope of the phase setting is the length of that gradient.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space)
open Bel (ChartPoint ChartSpace)
open Optical.AngularGeometry.NormalSlab (slice_deriv time_deriv)
open Optical.Lapse (Framed slab)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} (B : Framed S) {f : ChartPoint → ℝ} {z : ChartPoint}

theorem time_rate (hz : z ∈ slab S) (hf : DifferentiableWithinAt ℝ f (slab S) z) :
    fderivWithin ℝ f (slab S) z (B.T z) = B.product.rate z f := by
  have h := (time_deriv (J := B.times) hf).derivWithin
    (Time.uniqueDiff B.times.connected (Optical.AngularGeometry.NormalSlab.nontrivial _) _ hz.1)
  have he : B.T z = (B.n z)⁻¹ • ((1:ℝ),(0:ChartSpace)) :=
    Prod.ext (by simp [Optical.Lapse.Fields.T]) (by simp [Optical.Lapse.Fields.T])
  rw [he,map_smul,smul_eq_mul]
  exact congrArg ((B.n z)⁻¹ * ·) h.symm

theorem space_pair (hz : z ∈ slab S) (hf : DifferentiableWithinAt ℝ f (slab S) z)
    (v : ChartSpace) : B.g z (B.product.grad z f) v = fderivWithin ℝ f (slab S) z (0,v) := by
  refine (B.product.grad_pair hz.1 f v).trans ?_
  have h := slice_deriv (J := B.times) hz.1 hf
  change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) (fun x => f (z.1,x)) z.2 : Space →L[ℝ] ℝ) v = _
  rw [mfderiv_eq_fderiv,h.fderiv]
  rfl

theorem deriv_split (hz : z ∈ slab S) (hf : DifferentiableWithinAt ℝ f (slab S) z)
    (X : ChartPoint) : fderivWithin ℝ f (slab S) z X =
      B.product.rate z f * (B.n z * X.1) + B.g z (B.product.grad z f) X.2 := by
  have hn := (B.n_pos hz).ne'
  have he : X = (B.n z * X.1) • B.T z + (0,X.2) :=
    Prod.ext (by simp [Optical.Lapse.Fields.T]; field_simp) (by simp [Optical.Lapse.Fields.T])
  conv_lhs => rw [he]
  rw [map_add,map_smul,time_rate B hz hf,space_pair B hz hf,smul_eq_mul,mul_comm]

variable {B} {q : B.times × Space}

theorem incl_mem_slab (q : B.times × Space) : incl q ∈ slab S := ⟨q.1.property,mem_univ _⟩

theorem normal_rate (hf : DifferentiableWithinAt ℝ f (slab S) (incl q)) :
    mvfderiv A (f ∘ incl) q (normal A B.field (cutClock B.times) q) =
      B.product.rate (incl q) f := by
  rw [SlabMetric.restrict_deriv (P := B.slabMetric) hf,B.slabMetric.normal_eq]
  exact time_rate B (incl_mem_slab q) hf

theorem gradient_split (hf : DifferentiableWithinAt ℝ f (slab S) (incl q)) :
    dι q (gradient A B.field (f ∘ incl) q) =
      -B.product.rate (incl q) f • B.T (incl q) + (0,B.product.grad (incl q) f) := by
  have hz := incl_mem_slab q
  have hn := (B.n_pos hz).ne'
  refine SlabMetric.restrict_gradient (P := B.slabMetric) hf fun X => ?_
  refine Eq.trans ?_ (deriv_split B hz hf X).symm
  change B.metric (incl q) _ X = _
  rw [map_add,map_smul,add_apply,smul_apply,B.normal,B.metric_apply]
  simp only [smul_eq_mul]
  ring

theorem slice_gradient (hf : DifferentiableWithinAt ℝ f (slab S) (incl q)) :
    dι q (Coarea.sliceGradient A B.field (cutClock B.times) (f ∘ incl) q) =
      (0,B.product.grad (incl q) f) := by
  rw [Coarea.sliceGradient,map_add,map_smul,gradient_split hf,normal_rate hf,
    B.slabMetric.normal_eq]
  change -B.product.rate (incl q) f • B.T (incl q) + (0,B.product.grad (incl q) f) +
    B.product.rate (incl q) f • B.T (incl q) = _
  rw [neg_smul]
  abel

theorem slope_length (hf : DifferentiableWithinAt ℝ f (slab S) (incl q)) :
    Coarea.slope A B.field (cutClock B.times) (f ∘ incl) q =
      B.product.length (incl q) (B.product.grad (incl q) f) := by
  rw [Coarea.slope,SlabMetric.field_apply,slice_gradient hf]
  refine congrArg Real.sqrt ?_
  change B.metric (incl q) _ _ = _
  rw [B.metric_apply]
  simp only [mul_zero,zero_add]
  rfl

end Curvature.Strategy.Provisional
