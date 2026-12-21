import Curvature.Registration.Reference.Normal
import Curvature.Geometry.EmbeddedClock

/-!
# Pushing the reference normal to the manifold

The normal is the inverse differential applied to the coordinate
normal. This gives a smooth tangent field on the entire chart source,
future unit and perpendicular to the kernel of the actual time differential.

See `st:registration:reference-setting`.
-/

open Filter Module Set IsManifold Manifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Reference

open Scalar (Target)
open Sobolev (axis)
open Atlas (differential vectorCoords)

local notation "I" => 𝓘(ℝ,Target)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Target M] [IsManifold I ∞ M]
    (R : Reference M) {p : M} {x : Target}

def T (p : M) : TangentSpace I p :=
  (mfderiv I I R.y p).inverse (R.ν (R.y p))

theorem T_chart (hp : p ∈ R.y.source) :
    differential R.chart hp (R.T p) = R.ν (R.y p) :=
  (show (mfderiv I I R.y p).IsInvertible from ⟨differential R.chart hp,rfl⟩).self_apply_inverse _

theorem T_apply (hp : p ∈ R.y.source) :
    R.T p = (differential R.chart hp).symm (R.ν (R.y p)) :=
  (differential R.chart hp).eq_symm_apply.mpr (R.T_chart hp)

theorem T_push (hx : x ∈ R.V) : R.T (R.y.symm x) = mfderiv I I R.y.symm x (R.ν x) := by
  obtain ⟨p,hp,rfl⟩ := R.y.surjOn hx
  rw [R.y.left_inv hp]
  exact R.T_apply hp

theorem T_coordinates : EqOn (vectorCoords R.y R.T) R.ν R.V := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := R.y.surjOn hx
  rw [Atlas.vectorCoords_apply R.chart hp,R.T_chart hp]

theorem T_smooth : SmoothOn R.T R.y.source := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  rw [← Atlas.vectorCoords_regularAt_iff R.chart hp (by simp)]
  have he : vectorCoords R.y R.T =ᶠ[𝓝 (R.y p)] R.ν :=
    (R.V_open.eventually_mem (R.y.map_source hp)).mono fun _ hz => R.T_coordinates hz
  exact (R.ν_smooth.contDiffAt (R.V_open.mem_nhds (R.y.map_source hp))).congr_of_eventuallyEq he

theorem T_future (hp : p ∈ R.y.source) : R.o.future p (R.T p) := by
  rw [R.T_apply hp]
  exact (R.Future_chart hp _).mp (R.ν_future (R.y.map_source hp))

theorem T_unit (hp : p ∈ R.y.source) : R.g p (R.T p) (R.T p) = -1 := by
  rw [R.T_apply hp,← R.G_apply hp,R.ν_unit _ (R.y.map_source hp)]

theorem T_orthogonal (hp : p ∈ R.y.source) {w : TangentSpace I p}
    (hw : mvfderiv I R.τ p w = 0) : R.g p (R.T p) w = 0 := by
  rw [R.dτ hp] at hw
  rw [← R.isometry hp,← Atlas.differential_apply R.chart hp,R.T_chart hp]
  exact R.ν_orthogonal (R.y.map_source hp) hw

theorem T_unique (hp : p ∈ R.y.source) {w : TangentSpace I p}
    (hu : R.g p w w = -1) (hf : R.o.future p w)
    (ho : ∀ v, mvfderiv I R.τ p v = 0 → R.g p w v = 0) : w = R.T p := by
  let L := differential R.chart hp
  apply L.injective
  rw [show L (R.T p) = _ from R.T_chart hp]
  apply R.ν_unique (R.y.map_source hp)
  · exact (R.isometry hp w w).trans hu
  · rw [R.Future_chart hp,L.symm_apply_apply]
    exact hf
  · intro v hv
    rw [R.G_apply hp,L.symm_apply_apply]
    apply ho
    rw [R.dτ hp,L.apply_symm_apply]
    exact hv

theorem T_derivative (hp : p ∈ R.y.source) (u : TangentSpace I p) :
    differential R.chart hp (R.metric.toSmoothMetric.vectorDerivative R.T p u) =
      fderiv ℝ R.ν (R.y p) (differential R.chart hp u) +
        Chart.christoffel R.G (R.y p) (differential R.chart hp u) (R.ν (R.y p)) := by
  have ht := (R.T_smooth.contMDiffAt (R.y.open_source.mem_nhds hp)).mdifferentiableAt
    (by simp)
  have he : vectorCoords R.y R.T =ᶠ[𝓝 (R.y p)] R.ν :=
    (R.V_open.eventually_mem (R.y.map_source hp)).mono fun _ hz => R.T_coordinates hz
  rw [R.metric.toSmoothMetric.vectorDerivative_inChart R.chart hp ht,
    he.fderiv_eq (𝕜 := ℝ),R.T_chart hp]
  rfl

theorem T_representative (hp : p ∈ R.y.source) :
    ∃ (Y : Target → Target) (U : Set Target), VectorRepresentative I R.T p p Y U := by
  let χ := chartAt Target p
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  let U := χ.target ∩ χ.symm ⁻¹' R.y.source
  have ho : IsOpen U := χ.isOpen_inter_preimage_symm R.y.open_source
  have h₀ : p ∈ χ.source := mem_chart_source _ _
  refine ⟨vectorCoords χ R.T,U,ho,?_,Atlas.vectorCoords_regularOn hχ (by simp)
    R.y.open_source R.T_smooth,?_⟩
  · change χ p ∈ U
    exact ⟨χ.map_source h₀,by rwa [mem_preimage,χ.left_inv h₀]⟩
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := (extChartAt I p).surjOn hz.1
    rw [vectorEntry_apply hq]
    exact Atlas.vectorCoords_apply hχ (by rwa [← extChartAt_source I]) R.T

end Curvature.Registration.Reference
