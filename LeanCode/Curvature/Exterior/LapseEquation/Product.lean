import Curvature.Einstein.BottomConstraints.Slices
import Curvature.Exterior.Input
import Curvature.Geometry.LapseEquation.Evolution

/-!
# A normal product chart at a point of the physical slab

For `st:fd094-1:lapse-size` use the linear identification of time
and space with the four Cartesian coordinates. The local extension
is a normal metric on an open set. Its Ricci tensor is required to
vanish only on the part of that set lying in the original slab.
-/

open Filter Module Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.LapseEquation

open Harmonic (X)
open Einstein (spacetime point)
open Einstein.BottomConstraints (NormalExtension ambient ambient_apply)

abbrev Product := ℝ × X

variable {f : Fields} (A : NormalExtension f.S univ f.n f.g)

def region : Set Product := spacetime ⁻¹' A.V

def lapse : Product → ℝ := A.N ∘ spacetime

def spatial (z : Product) : Chart.Form X := RicciCoordinates.form (A.G (spacetime z)).val

def metric (z : Product) : Chart.Form Product :=
  let L := spacetime.toContinuousLinearMap
  (L.precomp ℝ).comp ((ambient A.N A.G (spacetime z)).comp L)

theorem metric_apply (z u v : Product) :
    metric A z u v = ambient A.N A.G (spacetime z) (spacetime u) (spacetime v) := rfl

theorem isMetric : Chart.IsMetricOn (metric A) (region A) := by
  have hs : ContDiffOn ℝ ∞ (ambient A.N A.G ∘ spacetime) (region A) :=
    A.metric.smooth.comp spacetime.contDiff.contDiffOn (mapsTo_preimage _ _)
  refine ⟨A.openSet.preimage spacetime.continuous,?_,
    fun _ hz u v => A.metric.symm _ hz (spacetime u) (spacetime v),?_⟩
  · exact contDiffOn_const.clm_comp (hs.clm_comp contDiffOn_const)
  · intro z hz
    apply Chart.Form.invertible_of_injective
    intro u v huv
    apply spacetime.injective
    apply (A.metric.invertible (spacetime z) hz).injective
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨w,rfl⟩ := spacetime.surjective w
    exact DFunLike.congr_fun huv w

theorem pullback : Chart.MetricPullbackOn spacetime (metric A) (ambient A.N A.G)
    (region A) (region A) A.V := by
  refine ⟨isMetric A,A.metric,spacetime.contDiff.contDiffOn,(isMetric A).isOpen.uniqueDiffOn,
    Subset.rfl,mapsTo_preimage _ _,spacetime.toLinearEquiv.finrank_eq,fun _ _ _ _ => ?_⟩
  rw [spacetime.fderiv]
  rfl

theorem block : NormalFoliation.Block (region A) (lapse A) (spatial A) (metric A) := by
  have hm : MapsTo spacetime (region A) A.V := mapsTo_preimage _ _
  refine ⟨isMetric A,A.lapse.comp spacetime.contDiff.contDiffOn hm,
    fun z hz => A.positive _ (hm hz),?_,
    fun _ hz _ hv => Parabolic.Graph.form_positive (A.definite _ (hm hz)) hv,?_⟩
  · have hs := A.spatial.comp spacetime.contDiff.contDiffOn hm
    unfold spatial RicciCoordinates.form
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (Einstein.symmetric_entry hs i j).smul contDiffOn_const
  · intro z _ u v
    rw [metric_apply,ambient_apply,Einstein.spacetime_apply u,Einstein.spacetime_apply v,
      Einstein.point_time,Einstein.point_time,Einstein.spacePart_point,Einstein.spacePart_point,
      ← mul_assoc]
    rfl

theorem ricci {p : Parameters} {η : ℝ} (d : Input p η f)
    {z : Product} (hz : z ∈ region A) (ht : z.1 ∈ Icc 0 f.S) : Chart.ricci (metric A) z = 0 := by
  have hh : spacetime z ∈ f.D := Einstein.BottomConstraints.mem_domain.mpr ⟨ht,mem_univ _⟩
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [(pullback A).ricci_map hz,A.ricci d.geometry ⟨hh,hz⟩,zero_apply,zero_apply,
    zero_apply,zero_apply]

end Curvature.Exterior.LapseEquation
