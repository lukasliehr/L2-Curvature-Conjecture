import Curvature.Initial.FluxDerivative.Components
import Curvature.Initial.LapseBridge.Action
import Curvature.Initial.PrefixTilt.Frame

/-!
# Differentiating a fixed graph-coordinate tangent vector

For `st:fd069-2:differentiated`, the ambient derivative of
the chart vector has zero horizontal projection. Its vertical
coefficient is determined by differentiating its orthogonality
to N. This also controls the transverse slot.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FluxDerivative
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed)
open RicciCoordinates (Mat form field)
open Continuity (times box frame length)
open Local (rotate)
open Sobolev (axis)
local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open LapseBridge (g k phase ambient tensor levels N T chart k_regular smoothData
  X Xj Z J M ρ a β A mem before leaf X_eq Z_eq smooth_Z)
open NormalLapseEstimate (R₀ W defectSize)
open PrefixTilt.Model (fr ortho fr_apply)
open SpatialBounds (thetaSize vLength partialLength)
open Continuity (derivativeLength tensorLength ricciLength)

open Parabolic.Graph (horizontal vertical point_split form_N_vertical form_N_X weight W_pos)
open ForcedStrip.Forcing.Joint (constant)
open Atlas
variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

def coordinate (j : Fin 2) (x : Ambient) : Ambient := Z H j x

theorem coordinate_diff (j : Fin 2) {x : Ambient} (hx : x ∈ LapseBridge.U H) :
    DifferentiableAt ℝ (coordinate H j) x :=
  ((contMDiffOn_vectorSpace_iff_contDiffOn.mp (smooth_Z H j)).contDiffAt
    ((levels H).open_set.mem_nhds hx)).differentiableAt (by simp)

theorem horizontal_fixed (j : Fin 2) (x : Ambient) :
    horizontal (coordinate H j x) = axis j := by
  unfold coordinate Z Parabolic.Graph.X
  exact Parabolic.Graph.horizontal_point ..

theorem vertical_derivative (j : Fin 2) {x : Ambient} (hx : x ∈ LapseBridge.U H) (v : Ambient) :
    fderiv ℝ (coordinate H j) x v =
      vertical (fderiv ℝ (coordinate H j) x v) • axis 2 := by
  have he : horizontal ∘ coordinate H j = fun _ => axis j := funext (horizontal_fixed H j)
  have ho : horizontal (fderiv ℝ (coordinate H j) x v) = 0 := by
    have hh := DFunLike.congr_fun (horizontal.hasFDerivAt.comp x
      (coordinate_diff H j hx).hasFDerivAt).fderiv v
    rw [he,fderiv_const_apply,zero_apply] at hh
    exact hh.symm
  exact (point_split _).symm.trans (by rw [ho,ConnectionTrace.point_vertical_smul])

theorem tangent (j : Fin 2) {x : Ambient} (hx : x ∈ LapseBridge.U H) :
    ambient H x (N H x) (Z H j x) = 0 := by
  obtain ⟨⟨s,y⟩,hs,rfl⟩ := hx
  change ambient H (X H s y) (N H (X H s y)) (Z H j (X H s y)) = 0
  rw [LapseBridge.normal_eq H hs.1,Z_eq H j hs.1]
  exact form_N_X ((smoothData H).positive _) _ _

theorem compatibility (j : Fin 2) {x : Ambient} (hx : x ∈ LapseBridge.U H) (v : Ambient) :
    ambient H x ((levels H).metric.vectorDerivative (N H) x v) (Z H j x) +
      ambient H x (N H x) ((levels H).metric.vectorDerivative (Z H j) x v) = 0 := by
  have he : (fun y => ambient H y (N H y) (Z H j y)) =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
    ((levels H).open_set.eventually_mem hx).mono fun _ hy => tangent H j hy
  have hh : act (constant v) (fun y => ambient H y (N H y) (Z H j y)) x = 0 := by
    unfold act mvfderiv
    rw [he.mfderiv_eq,mfderiv_const]
    rfl
  rw [(levels H).metric.toSmoothMetric.cov_compatible (constant v)
    (((levels H).smooth_normal.contMDiffAt ((levels H).open_set.mem_nhds hx)).mdifferentiableAt
      (by simp)) (((smooth_Z H j).contMDiffAt ((levels H).open_set.mem_nhds hx)).mdifferentiableAt
      (by simp))] at hh
  exact hh

theorem coordinate_derivative (j : Fin 2) {x : Ambient} (hx : x ∈ LapseBridge.U H) (v : Ambient) :
    (levels H).metric.vectorDerivative (Z H j) x v =
      fderiv ℝ (coordinate H j) x v + Chart.christoffel (field (g H)) x v (Z H j x) :=
  PrefixTilt.Model.vector_eq (chart H) hx (X := Z H j) (V := coordinate H j)
    (((smooth_Z H j).contMDiffAt ((levels H).open_set.mem_nhds hx)).mdifferentiableAt (by simp))
    (fun _ _ => rfl) v

variable {s : ℝ} (hs : s ∈ times b) (y : Plane)
include hs

theorem normal_vertical :
    ambient H (X H s y) (N H (X H s y)) (axis 2) = (weight (g H) u.solution.f (s,y))⁻¹ := by
  rw [LapseBridge.normal_eq H (before H hs),X_eq H hs,Parabolic.Graph.normal,LapseBridge.f,
    GraphExtension.slope_at hs.1,GraphExtension.Phi_at hs.1]
  exact form_N_vertical ((smoothData H).positive _) _

theorem component_identity (j : Fin 2) (v : Ambient) :
    let x := X H s y
    let V := (levels H).metric.vectorDerivative (N H) x v
    let L := Chart.christoffel (field (g H)) x v (Z H j x)
    let t := vertical (fderiv ℝ (coordinate H j) x v)
    ambient H x V (Z H j x) + (t * (weight (g H) u.solution.f (s,y))⁻¹ +
      ambient H x (N H x) L) = 0 := by
  have hx := mem H (before H hs) y
  have hh := compatibility H j hx v
  rw [coordinate_derivative H j hx,vertical_derivative H j hx,map_add,map_smul,smul_eq_mul,
    normal_vertical H hs y] at hh
  exact hh

end Curvature.Initial.FluxDerivative
