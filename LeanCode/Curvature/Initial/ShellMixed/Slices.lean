import Curvature.Initial.ShellMixed.Words
import Curvature.Initial.ShellComposition.Smooth

/-!
# Restriction of joint directional derivatives to either factor
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellMixed
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ strip)
open Parabolic.Interior (Event Q Elliptic)
open Parabolic.Interior.Mixed (Letter Word jet)
open Sobolev (directional axis)
open OverlapCylinder (ℓ ell_pos)
open Local.Rotation (Index)
open InverseJets (Target Slot space marked Restricted)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ShellComposition (directional_smooth)
open Parabolic.Interior.Mixed (direction)

variable {Ω : Set Target} {u : Target → ℝ} {a : Plane} {z : Label}
    (ho : IsOpen Ω) (hu : ContDiffOn ℝ ∞ u Ω)

include ho hu

theorem slice_ST (s : Word) (p : List (Fin 2)) (hy : (a,z) ∈ Ω) :
    directional (s.map axisST ++ p.map axisP) u (a,z) =
      jet s (fun y => directional (p.map axisP) u (a,y)) z := by
  induction s generalizing z with
  | nil => rfl
  | cons i s ih =>
    let L := s.map axisST ++ p.map axisP
    have hh := ((directional_smooth ho hu L).contDiffAt (ho.mem_nhds hy)).differentiableAt
      (by simp)
    have h₁ := hh.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) a z)
    have h₂ : (fun y => directional L u (a,y)) =ᶠ[𝓝 z]
        jet s (fun y => directional (p.map axisP) u (a,y)) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt
        |>.preimage_mem_nhds (ho.mem_nhds hy)] with y h using ih h
    change fderiv ℝ (directional L u) (a,z) (axisST i) =
      fderiv ℝ (jet s _) z (direction i)
    rw [← h₂.fderiv_eq]
    exact (DFunLike.congr_fun h₁.fderiv (direction i)).symm

theorem slice_param (p : List (Fin 2)) (hy : (a,z) ∈ Ω) :
    directional (p.map axisP) u (a,z) =
      directional (p.map axis) (fun l => u (l,z)) a := by
  induction p generalizing a with
  | nil => rfl
  | cons j p ih =>
    have hh := ((directional_smooth ho hu (p.map axisP)).contDiffAt
      (ho.mem_nhds hy)).differentiableAt (by simp)
    have h₁ := hh.hasFDerivAt.comp a (hasFDerivAt_prodMk_left (𝕜 := ℝ) a z)
    have h₂ : (fun l => directional (p.map axisP) u (l,z)) =ᶠ[𝓝 a]
        directional (p.map axis) (fun l => u (l,z)) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt
        |>.preimage_mem_nhds (ho.mem_nhds hy)] with l h using ih h
    change fderiv ℝ (directional (p.map axisP) u) (a,z) (axisP j) =
      fderiv ℝ (directional (p.map axis) _) a (axis j)
    rw [← h₂.fderiv_eq]
    exact (DFunLike.congr_fun h₁.fderiv (axis j)).symm

omit ho hu in
theorem jet_congr {f g : Label → ℝ} (he : f =ᶠ[𝓝 z] g) (s : Word) :
    jet s f z = jet s g z := by
  induction s generalizing z with
  | nil => exact he.self_of_nhds
  | cons i s ih =>
    have hh : jet s f =ᶠ[𝓝 z] jet s g :=
      he.eventuallyEq_nhds.mono fun _ hy => ih hy
    exact DFunLike.congr_fun (hh.fderiv_eq (𝕜 := ℝ)) (direction i)

theorem slices (s : Word) (p : List (Fin 2)) (hy : (a,z) ∈ Ω) :
    directional (s.map axisST ++ p.map axisP) u (a,z) =
      jet s (fun y => directional (p.map axis) (fun l => u (l,y)) a) z := by
  rw [slice_ST ho hu s p hy]
  refine jet_congr ?_ _
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt
    |>.preimage_mem_nhds (ho.mem_nhds hy)] with y h using slice_param ho hu p h

end Curvature.Initial.ShellMixed
