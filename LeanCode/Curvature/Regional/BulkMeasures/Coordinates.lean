import Curvature.Regional.Balance.Basic
import Curvature.Measure.ProductVolume

/-!
# The reference spacetime chart in Euclidean four-space

For `st:a20-low-transfer-masks:balance`, concatenate time and space
without changing Lebesgue measure. Transport the differential within
the original parameter set, including a possible upper face.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional.Balance.Chart
open Registration
open Einstein (spacetime)
open Bel (ChartPoint ChartSpace Region)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {terminal : Bool} {R : UnitSlab terminal} {B : Region} (A : Chart R B)

theorem volume_spacetime : MeasurePreserving spacetime volume volume := by
  have he : spacetime = prependTime 3 := by
    ext z i
    cases i using Fin.cases with
    | zero =>
      rw [Einstein.spacetime_apply,Einstein.point_time]
      exact (prependTime_first z.1 z.2).symm
    | succ i =>
      have hh := concat_natAdd ((OrthonormalBasis.singleton (Fin 1) ℝ).repr z.1) z.2 i
      have ha : Fin.natAdd 1 i = i.succ := by ext; simp; omega
      rw [ha] at hh
      simpa [prependTime] using hh.symm
  rw [he]
  exact measurePreserving_prependTime 3

def bulkCoordinates : MetricCoordinates L R.M where
  source := spacetime.symm ⁻¹' B.O
  target := A.e.target
  toFun := A.Y ∘ spacetime.symm
  invFun := spacetime ∘ A.e.invFun
  map_source' _ hy := A.mem_target hy
  map_target' q hq := by
    rw [mem_preimage,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,← A.source]
    exact A.e.map_target' hq
  left_inv' y hy := by
    rw [Function.comp_apply,Function.comp_apply,Y,A.e.left_inv' (A.mem_source hy),
      ContinuousLinearEquiv.apply_symm_apply]
  right_inv' q hq := by
    rw [Function.comp_apply,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply]
    exact A.e.right_inv' hq
  source_borel := by
    have hm : MeasurableSet B.O :=
      B.openW.measurableSet.inter B.allowed_closed.measurableSet
    rw [← BorelSpace.measurable_eq (α := E₄)]
    exact hm.preimage spacetime.symm.continuous.measurable
  source_unique := spacetime.symm.uniqueDiffOn_preimage_iff.mpr B.unique
  target_open := A.target_open
  parametrization :=
    (A.smooth.comp spacetime.symm.contDiff.contMDiff.contMDiffOn
      (mapsTo_preimage _ _)).of_le (by simp)
  coordinates :=
    (spacetime.contDiff.contMDiff.comp_contMDiffOn A.inverse).of_le (by simp)

theorem bulk_derivative {x : E₄} (hx : spacetime.symm x ∈ B.O) (u : E₄) :
    A.bulkCoordinates.paramD x u = A.dY (spacetime.symm x) (spacetime.symm u) := by
  have hu : UniqueDiffWithinAt ℝ (spacetime.symm ⁻¹' B.O) x :=
    A.bulkCoordinates.source_unique x hx
  have hd : MDifferentiableAt 𝓘(ℝ,E₄) D₄ spacetime.symm x := spacetime.symm.differentiableAt.mdifferentiableAt
  have hh := mfderivWithin_comp x ((A.smooth _ hx).mdifferentiableWithinAt (by simp))
    hd.mdifferentiableWithinAt (mapsTo_preimage spacetime.symm B.O) hu.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,
    spacetime.symm.hasFDerivAt.hasFDerivWithinAt.fderivWithin hu] at hh
  exact DFunLike.congr_fun hh u

theorem bulk_density {z : ChartPoint} (hz : z ∈ B.O) :
    A.bulkCoordinates.density (EuclideanSpace.basisFun (Fin 4) ℝ) R.g (spacetime z) =
      B.density z := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have he (x : E₄) (hx : spacetime.symm x ∈ B.O) :
      Curvature.Chart.gram (A.bulkCoordinates.form R.g x) b.toBasis =
        Curvature.Chart.gram (B.g (spacetime.symm x)) Region.basis := by
    ext i j
    rw [Curvature.Chart.gram_apply,Curvature.Chart.gram_apply,MetricCoordinates.form_apply,
      A.bulk_derivative hx,A.bulk_derivative hx]
    exact A.metric _ hx _ _
  have hx : spacetime.symm (spacetime z) ∈ B.O := by rwa [ContinuousLinearEquiv.symm_apply_apply]
  rw [MetricCoordinates.density,metricDensity,he _ hx,ContinuousLinearEquiv.symm_apply_apply]
  rfl

end Curvature.Regional.Balance.Chart
