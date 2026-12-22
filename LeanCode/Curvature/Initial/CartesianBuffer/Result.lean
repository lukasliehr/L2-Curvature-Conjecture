import Curvature.Initial.CartesianBuffer.Shell

/-!
# The differential of the glued phase in Cartesian and angular slots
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

structure Result (F : ForcedStrip.Phase) (φ : CutoffData.Spatial)
    (G ε : ℝ) (C H : ℕ → ℝ) : Prop where
  graph : StripBounds F G ε
  phase_bounds : Glued F φ G ε
  uncut : ∀ x ∈ shell, ∀ w j l, l ≤ 2 → length (R F) w j l x ≤ C j * ε
  cut : ∀ x : Ambient, 11/16 ≤ ‖x‖ ∧ ‖x‖ ≤ 3/2 → ∀ w j l, l ≤ 2 →
    length (Bounds.deviation (U φ F)) w j l x ≤ H j * ε
  gradient : ∀ w x, ‖Optical.Dx (U φ F) w x - innerSL ℝ w.val‖ ≤ K G C H * ε
  cartesian : ∀ w x, length (Bounds.deviation (U φ F)) w 1 0 x ≤ K G C H * ε
  mixed : ∀ w x, length (Bounds.deviation (U φ F)) w 1 1 x ≤ K G C H * ε
  exterior : ∀ w x, 9/8 ≤ ‖x‖ →
    length (Bounds.deviation (U φ F)) w 2 0 x +
    length (Bounds.deviation (U φ F)) w 3 0 x +
    length (Bounds.deviation (U φ F)) w 1 1 x ≤ K G C H * ε

local notation "F" => phase S B
local notation "η" => D.d.η.toReal
local notation "T" => Bounds.deviation (U φ (phase S B))
local notation "C" => cost P M
local notation "H" => after φ (cost P M) M

theorem result (hp : 0 < η) (hs : η ≤ OverlapSpatial.threshold P)
    (hM : 1 ≤ M) (h : Estimates P D S B M) :
    Result F φ (OverlapCylinder.K P) η C H := by
  have ht := strip P D S B hs
  have hu := glued P D S B φ ht
  have hx (x : Ambient) := cut P D S B φ hp hs hM h (x := x)
  have hd : ContMDiff I 𝓘(ℝ,ℝ) ∞ T := hu.smooth.sub Inversion.flat_smooth_phase
  have hG := OverlapCylinder.K_one P
  have hH := after_nonneg φ C M
  have hL := zero_le_one.trans (hM.trans (SelectedAngular.constant_ge (zero_le_one.trans hM) φ))
  have hb := differential («C» := C) hd (h.full φ) hL hp.le hG hH (after_one φ C M)
  refine ⟨ht,hu,fun _ hy => uncut P D S B hp hs hM h hy,fun _ hy => hx _ hy,?_,
    fun w x => (hb w x).2.1,fun w x => (hb w x).2.2,?_⟩
  · intro w x
    rw [← derivative P D S B φ hu]
    exact (hb w x).1
  intro w x hy
  have hf : ∀ y : Ambient, 3/2 ≤ ‖y‖ → ∀ w : Sphere, T (y,w) = 0 :=
    fun y hm w => sub_eq_zero.mpr (hu.exterior y hm w)
  have he := outside hf hp.le hH hx hy w (l := 0)
  exact K_joint hG hH C hp.le (outside hf hp.le hH hx hy w 1 le_rfl)
    (he 2 zero_le_one) (he 3 zero_le_one)

end Curvature.Initial.CartesianBuffer
