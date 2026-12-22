import Curvature.Initial.CartesianBuffer.Exterior
import Curvature.Initial.GluedLeaves.Differential
import Curvature.Initial.ShellMixed

/-!
# The common strip and estimates independent of the spatial cutoff
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CartesianBuffer
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open StripSelection (Frame phase)
open CutoffData (U R)
open SelectedAngular (Seed globalSize mixedSize mixed)
open ShellRound (entry component length)
open Sobolev (axis directional)
open CapArea (frame)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

variable {M ε : ℝ} {V : Seed} {w : Sphere} {x : Ambient}

open Annulus (CutoffInput Parameters)
open SelectedStrip (Preparation)
open NormalPacket (Member)
open OverlapCylinder (shell)
open SelectedAngular (Estimates)
open Extension.Classical (Setup)

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    (P : Preparation p) (D : CutoffInput p) (S : Member P D) (B : Frame)
    (φ : CutoffData.Spatial)
structure StripBounds (F : ForcedStrip.Phase) (G ε : ℝ) : Prop where
  height : ∀ w, OverlapCylinder.Result (F.f w) (F.dt w) G ε
  inside : ∀ w, ball (0:Ambient) (7/4) ⊆ F.inside w
  joint : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ F.u F.interiorSet
  small : G * ε ≤ 1/128

structure Glued (F : ForcedStrip.Phase) (φ : CutoffData.Spatial) (G ε : ℝ) : Prop where
  smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ (U φ F)
  core : ∀ x : Ambient, ‖x‖ ≤ 5/4 → ∀ w : Sphere, U φ F (x,w) = F.u (x,w)
  exterior : ∀ x : Ambient, 3/2 ≤ ‖x‖ → ∀ w : Sphere, U φ F (x,w) = ⟪x,w.val⟫
  error : ∀ x w, |Bounds.deviation (U φ F) (x,w)| ≤ G * ε
  value : ∀ x : Ambient, ‖x‖ ≤ 3/2 → ∀ w : Sphere, |U φ F (x,w)| ≤ 13/8

local notation "F" => phase S B
local notation "η" => D.d.η.toReal
local notation "T" => Bounds.deviation (U φ (phase S B))

theorem strip (hs : η ≤ OverlapSpatial.threshold P) :
    StripBounds F (OverlapCylinder.K P) η := by
  have hh := hs.trans (OverlapSpatial.cylinder_threshold P)
  exact ⟨fun w => OverlapCylinder.estimate P D hh S (B.orthogonal w),
    StripSelection.ball_subset S B,StripSelection.smooth_joint S B,OverlapCylinder.small P hh⟩

theorem glued (h : StripBounds F (OverlapCylinder.K P) η) :
    Glued F φ (OverlapCylinder.K P) η := by
  have he (x : Ambient) (w : Sphere) : |T (x,w)| ≤ OverlapCylinder.K P * η := by
    by_cases hx : x ∈ (F).inside w
    · have ha := GluedLeaves.uncut (StripSelection.s2 S B) (h.height w) hx
      rw [SelectedCutoff.deviation,abs_mul,abs_of_nonneg (φ.range x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (φ.range x).2).trans ha.1
    rw [Bounds.deviation,Pi.sub_apply,CutoffData.U_outside _ _ hx]
    change |⟪x,w.val⟫ - ⟪x,w.val⟫| ≤ _
    rw [sub_self,abs_zero]
    exact mul_nonneg (zero_le_one.trans (OverlapCylinder.K_one P)) ENNReal.toReal_nonneg
  refine ⟨SelectedCutoff.smooth S B φ,fun _ hx w => CutoffData.U_core φ _ (h.inside w) hx,
    fun _ hx _ => CutoffData.U_exterior φ _ hx,he,?_⟩
  intro x hx w
  have hh := (he x w).trans h.small
  change |U φ F (x,w) - ⟪x,w.val⟫| ≤ _ at hh
  have hv := abs_real_inner_le_norm x w.val
  rw [norm_eq_of_mem_sphere,mul_one] at hv
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hv).1],by linarith [(abs_le.mp hv).2]⟩

theorem derivative (h : Glued F φ (OverlapCylinder.K P) η) (w : Sphere) (x : Ambient) :
    Optical.Dx T w x = Optical.Dx (U φ F) w x - innerSL ℝ w.val := by
  have hi := (SeedChart.spatial_smooth h.smooth w).differentiable (by simp) x
  have he : (fun y => T (y,w)) = (fun y => U φ F (y,w)) - ⇑(innerSL ℝ w.val) :=
    funext fun _ => congrArg (_ - ·) (real_inner_comm _ _)
  rw [Optical.Dx,he]
  exact (hi.hasFDerivAt.sub (innerSL ℝ w.val).hasFDerivAt).fderiv

end Curvature.Initial.CartesianBuffer
