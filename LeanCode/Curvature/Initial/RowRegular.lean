import Curvature.Initial.RowRegular.Form
import Curvature.Initial.RowRegular.Mixed

/-!
# Smooth raw fields in the double divergence

For Lemma 62.16 (`st:fd084-1:field-norms`), every first, normal and
second Cartesian component is jointly smooth and vanishes on the
strict exterior. The same support and regularity hold after freezing
the first fields at the left centre.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowRegular
open Angular (Sphere Space)
open StructuredSymbol (Pair)
open RowFields (Regular)
open Rows (Side Kind Low High)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable (P : Pair) (s : Side)

theorem low_smooth (a : Low) : ContMDiff I 𝓘(ℝ,ℂ) ∞
    (fun z : Space × Sphere => RowFields.low P s a z.2 z.1) := by
  have hc (i : Fin 3) : ContMDiff I 𝓘(ℝ,Space) ∞ (fun _ : Space × Sphere => axis i) :=
    contMDiff_const
  cases a with
  | form b i j =>
    exact Complex.ofRealCLM.contDiff.contMDiff.comp
      (((form_smooth P s b).clm_apply (hc i)).clm_apply (hc j))
  | alpha i =>
    exact Complex.ofRealCLM.contDiff.contMDiff.comp
      ((EuclideanSpace.proj i).contDiff.contMDiff.comp (alpha_smooth P))
  | tangent i => exact (partial_smooth (symbol_smooth P s)).clm_apply (project_smooth P i)
  | normal k => exact (partial_smooth (scalar_smooth P s k)).clm_apply (normal_smooth P)

theorem high_smooth (a : High) : ContMDiff I 𝓘(ℝ,ℂ) ∞
    (fun z : Space × Sphere => RowFields.high P s a z.2 z.1) := by
  cases a with
  | form b i j k => exact Complex.ofRealCLM.contDiff.contMDiff.comp (formD_smooth P s b i j k)
  | hessian k i j => exact complex_hessian_smooth P s k i j

theorem low (a : Low) : Regular P (RowFields.low P s a) := by
  refine ⟨(low_smooth P s a).continuous.comp continuous_swap,fun w x hx => ?_⟩
  cases a with
  | form b i j => simp [RowFields.low,form_exterior P s b w x hx]
  | alpha i => simp [RowFields.low,alpha_exterior P w x hx]
  | tangent i => simp [RowFields.low,symbol_derivative_exterior P s w x hx]
  | normal k => simp [RowFields.low,scalar_derivative_exterior P s k w x hx]

theorem high (a : High) : Regular P (RowFields.high P s a) := by
  refine ⟨(high_smooth P s a).continuous.comp continuous_swap,fun w x hx => ?_⟩
  cases a with
  | form b i j k => simp [RowFields.high,formD_exterior P s b w x hx]
  | hessian k i j => exact complex_hessian_exterior P s k w x hx _ _

theorem frozen_smooth (a : Low) : ContDiff ℝ ∞ (RowFields.frozen P a) := by
  unfold RowFields.frozen
  split
  · exact contDiff_const
  exact ((low_smooth P .left a).comp
    (contMDiff_id.prodMk (contMDiff_const (c := P.pair.left.center)))).contDiff

theorem frozen (a : Low) : Regular P (fun _ => RowFields.frozen P a) := by
  refine ⟨(frozen_smooth P a).continuous.comp continuous_snd,fun _ x hx => ?_⟩
  unfold RowFields.frozen
  split
  · rfl
  exact (low P .left a).zero _ x hx

end Curvature.Initial.RowRegular
