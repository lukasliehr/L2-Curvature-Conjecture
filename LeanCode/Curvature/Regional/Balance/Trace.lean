import Curvature.Regional.Balance.Flux
import Curvature.Regional.ChartMeasures

/-!
# L² trace integrals under the chart maps

In st:a20-low-transfer-masks:balance take the restriction to D
before mapping the leaf or face into the original development.
The identities include zero measures and empty traces.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional.Balance
open Registration
open Bel (ChartPoint ChartSpace Region)
open Angular (Sphere)
open Extension.Classical (Choices Setup ReferenceData)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {terminal : Bool}

open scoped NNReal

theorem integral_square {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) :
    (∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  have he : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) (by norm_num)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
    ((hf.pow_const 2).aestronglyMeasurable),← ENNReal.toReal_pow,he]
  refine congrArg ENNReal.toReal (lintegral_congr_ae (.of_forall fun x => ?_))
  dsimp only
  rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]

theorem trace_square {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {j : X → Z} {k : Y → Z}
    (hj : AEMeasurable j μ) (hk : Measurable k) (he : μ.map j = ν.map k)
    {f : Z → ℝ} (hf : Measurable f) :
    (∫ x, f (j x) ^ 2 ∂μ) = (eLpNorm (f ∘ k) 2 ν).toReal ^ 2 := by
  rw [← integral_square (hf.comp hk)]
  have hs : Measurable (fun z => f z ^ 2) := hf.pow_const _
  exact (integral_map hj hs.aestronglyMeasurable).symm.trans
    ((congrArg (fun m => ∫ z, f z ^ 2 ∂m) he).trans (integral_map hk.aemeasurable
      hs.aestronglyMeasurable))

namespace Chart
variable {R : UnitSlab terminal} {B : Region} (A : Chart R B) {z : ChartPoint}

theorem time_density (r : R.J) :
    B.energy B.omega r.val = 1/8 *
      (eLpNorm (length R (R.C.metric.jetTensor 0) ∘ R.j r) 2
        ((R.μ r).restrict (R.j r ⁻¹' A.D))).toReal ^ 2 := by
  have hc := B.compact_leaf r.val B.compact B.omega_subset
  have hs : B.omega ∩ B.leaf r.val ⊆ B.O := inter_subset_left.trans B.omega_subset
  have hy : AEMeasurable A.Y ((B.leafMeasure r.val).restrict (B.omega ∩ B.leaf r.val)) :=
    (A.smooth.continuousOn.mono hs).aemeasurable hc.measurableSet
  have hf := (continuousOn_univ.mp (curvature_continuous R univ).norm).measurable
  have he := trace_square hy (show Measurable (R.j r) from measurable_subtype_coe)
    (A.leaf_map r) hf
  rw [Bel.Region.energy,← he,← integral_const_mul]
  exact setIntegral_congr_fun hc.measurableSet fun _ h => A.density (hs h)

theorem face_density_of_map (P : UnitPhase R) (θ : Sphere) (v : ℝ)
    (he : (((A.phase P θ).measure v).restrict (B.omega ∩ (A.phase P θ).level v)).map A.Y =
      ((P.μL θ v).restrict (Subtype.val ⁻¹' A.D)).map Subtype.val) :
    (A.phase P θ).flux v B.omega = 1/4 *
      (faceNorm P (R.C.metric.jetTensor 0) A.D θ v).toReal ^ 2 := by
  have hc := (A.phase P θ).compact_level v B.compact B.omega_subset
  have hs : B.omega ∩ (A.phase P θ).level v ⊆ B.O := inter_subset_left.trans B.omega_subset
  have hy : AEMeasurable A.Y (((A.phase P θ).measure v).restrict
      (B.omega ∩ (A.phase P θ).level v)) :=
    (A.smooth.continuousOn.mono hs).aemeasurable hc.measurableSet
  have hf : Measurable (faceLength P (R.C.metric.jetTensor 0) θ) :=
    (continuousOn_univ.mp ((curvature_continuous R univ).insert P θ).norm).measurable
  have H := trace_square hy measurable_subtype_coe he hf
  rw [Bel.Phase.flux]
  apply congrArg ((1/4:ℝ) * ·)
  exact (setIntegral_congr_fun hc.measurableSet (fun _ h => A.flux_density P θ (hs h))).trans H

end Chart
end Curvature.Regional.Balance
