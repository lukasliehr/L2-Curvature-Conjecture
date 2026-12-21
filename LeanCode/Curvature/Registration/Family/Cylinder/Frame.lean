import Curvature.Registration.Family.Cylinder.Metric
import Curvature.Registration.Family.Phases.Pullback
import Curvature.SpatialCap.Setting

/-!
# Adapted frame and lapse in normal coordinates

For Definition 125.5(ii) (`st:fm188-1:family`), use the actual
signed frame at every point of the closed slab. All base points in
later identities are in that slab. Values of the basis outside it
play no role.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf Model)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace UnitSlab

variable (R : UnitSlab true) {z : Model}

open scoped Classical in
def coordFrame (z : Model) : Basis (Fin 4) ℝ Model :=
  if hz : z ∈ SpatialCap.slab then
    (R.C.frame (R.Y z)).map (R.coord_invertible hz).choose.symm.toLinearEquiv
  else Bel.Region.basis

theorem coordFrame_push (hz : z ∈ SpatialCap.slab) (i : Fin 4) :
    R.frame z.1 z.2 (R.coordFrame z i) = R.C.e i (R.Y z) := by
  let e := (R.coord_invertible hz).choose
  have he : e.toContinuousLinearMap = R.frame z.1 z.2 := (R.coord_invertible hz).choose_spec
  rw [coordFrame,dif_pos hz,Basis.map_apply]
  exact (DFunLike.congr_fun he _).symm.trans (e.apply_symm_apply _)

theorem coordFrame_eq (hz : z ∈ SpatialCap.slab) (i : Fin 4) :
    R.coordFrame z i = (R.frame z.1 z.2).inverse (R.C.e i (R.Y z)) := by
  rw [← R.coordFrame_push hz,(R.coord_invertible hz).inverse_apply_self]

theorem coordFrame_zero (hz : z ∈ SpatialCap.slab) :
    R.coordFrame z 0 = R.coordT z := by
  rw [R.coordFrame_eq hz,R.C.e_zero]
  rfl

theorem coordFrame_ortho (hz : z ∈ SpatialCap.slab) :
    Observer.LorentzFrame (R.coordMetric z).toBilinForm (R.coordFrame z) 0 := by
  intro i j
  rw [ContinuousLinearMap.toBilinForm_apply,R.coordMetric_apply,
    R.coordFrame_push hz,R.coordFrame_push hz]
  exact R.C.orthonormal _ i j

theorem coordFrame_smooth (i : Fin 4) :
    Bel.ChartSmooth SpatialCap.slab (fun z => R.coordFrame z i) := by
  intro z hz
  obtain ⟨f,U,ho,hm,hf,he⟩ := R.pullback_smooth (R.C.smooth i) z hz
  exact ⟨f,U,ho,hm,hf,fun y hy => (he hy).trans (R.coordFrame_eq hy.1 i).symm⟩

theorem coordT_smooth : Bel.ChartSmooth SpatialCap.slab R.coordT :=
  R.pullback_smooth (R.C.metric.smooth_normal R.slab.clock R.slab.timelike)

theorem coordN_smooth : Bel.ChartSmooth SpatialCap.slab (R.n ∘ R.Y) := by
  apply R.readout_smooth
  intro x
  obtain ⟨f,U,h⟩ := R.C.metric.smooth_lapse R.slab.clock R.slab.timelike x x
    (mem_extChartAt_source _)
  exact ⟨f,U,h.isOpen,h.mem,h.smooth,h.agrees⟩

theorem coord_velocity (hz : z ∈ SpatialCap.slab) :
    ScalarRegion.timeAxis = R.n (R.Y z) • R.coordT z := by
  apply (R.coord_invertible hz).injective
  rw [map_smul,R.coordT_push hz]
  exact Scalar.frame_time

end UnitSlab
end Curvature.Registration
