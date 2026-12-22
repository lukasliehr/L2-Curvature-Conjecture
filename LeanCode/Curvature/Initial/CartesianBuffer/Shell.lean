import Curvature.Initial.CartesianBuffer.Strip
import Curvature.Initial.ShellRound

/-!
# Mixed frame bounds from all restricted height jets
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
local notation "F" => phase S B
local notation "η" => D.d.η.toReal
local notation "T" => Bounds.deviation (U φ (phase S B))

def cost (P : Preparation p) (M : ℝ) (j : ℕ) :=
  ShellRound.constant j (ShellMixed.constant P M (j + 2))

theorem cost_pos (M : ℝ) (j : ℕ) : 0 < cost P M j :=
  ShellRound.constant_pos (zero_lt_one.trans_le (ShellMixed.constant_one ..)) j

variable (hp : 0 < D.d.η.toReal) (hs : D.d.η.toReal ≤ OverlapSpatial.threshold P)
    (hM : 1 ≤ M) (h : Estimates P D S B M)

include hp hs hM h

theorem uncut (hx : x ∈ shell) (w : Sphere) (j l : ℕ) (hl : l ≤ 2) :
    length (R F) w j l x ≤ cost P M j * η := by
  obtain ⟨i,hi⟩ := RotationCharts.cover w
  have ha := ShellRound.coords_mem i hi
  have hw := Local.Rotation.left (RotationCharts.inside i hi)
  have hc := (RotationCharts.Q_spec i (RotationCharts.coords_inside i ha)).1
  have hu := OverlapCylinder.estimate P D (hs.trans (OverlapSpatial.cylinder_threshold P)) S hc
  have he := (P.bounds (hs.trans (OverlapSpatial.threshold_mem P).2)).2.1
  have hm := zero_lt_one.trans_le (ShellMixed.constant_one P M (j+2))
  refine ShellRound.length_bound S B i ⟨hp,he⟩ hm hi hx hu ?_ hl
  intro n hn
  exact ShellMixed.at_shell P D hp hs S i ha B hM
    (ShellAngular.of_pointSize (h.local_bound w)) hw hx hn

theorem cut (hx : 11/16 ≤ ‖x‖ ∧ ‖x‖ ≤ 3/2) (w : Sphere) (j l : ℕ) (hl : l ≤ 2) :
    length T w j l x ≤ after φ (cost P M) M j * η := by
  have hx' : x ∈ shell := ⟨hx.1,hx.2.trans (by norm_num)⟩
  exact (ShellCutoff.estimate S B φ (cost P M) hp.le hx hl
    (w := w) (j := j) (fun k _ => uncut P D S B hp hs hM h hx' w k l hl)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le)

end Curvature.Initial.CartesianBuffer
