import Curvature.Initial.CartesianBuffer.Result

/-!
# Cartesian and angular derivatives across the shell, `st:initial-cont:cartesian-buffer:derivatives`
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

structure Constants (P : Preparation p) where
  M : ℝ
  δ : ℝ
  one : 1 ≤ M
  small : δ ∈ Ioc (0:ℝ) (OverlapSpatial.threshold P)
  angular : ∀ D : CutoffInput p, 0 < D.d.η.toReal → D.d.η.toReal ≤ δ →
    ∀ (S : Member P D) (B : Frame), Estimates P D S B M

theorem constants (P : Preparation p) : Nonempty (Constants P) := by
  obtain ⟨M,hM,δ,hδ,he⟩ := SelectedAngular.uniform P
  exact ⟨M,min δ (OverlapSpatial.threshold P),hM,
    ⟨lt_min hδ.1 (OverlapSpatial.threshold_mem P).1,min_le_right ..⟩,
    fun D hp hs => he D hp (le_min_iff.mp hs).1⟩

namespace Constants
variable {P : Preparation p} (W : Constants P)

def C := cost P W.M
def C' (φ : CutoffData.Spatial) := after φ W.C W.M
def common (φ : CutoffData.Spatial) := K (OverlapCylinder.K P) W.C (W.C' φ)

theorem nonnegative (j : ℕ) : 0 ≤ W.C j := (cost_pos ..).le
theorem nonnegative' (φ : CutoffData.Spatial) (j : ℕ) : 0 ≤ W.C' φ j := after_nonneg ..
theorem one_le (φ : CutoffData.Spatial) : 1 ≤ W.common φ :=
  K_one (OverlapCylinder.K_one P) (W.nonnegative' φ) _

theorem below : W.δ ≤ P.threshold := W.small.2.trans (OverlapSpatial.threshold_mem P).2
theorem unit : W.δ ≤ 1 := (P.bounds W.below).2.1
theorem smallness : OverlapCylinder.K P * W.δ ≤ 1/8 :=
  (OverlapCylinder.small P (W.small.2.trans (OverlapSpatial.cylinder_threshold P))).trans
    (by norm_num)

theorem estimates (φ : CutoffData.Spatial) (D : CutoffInput p)
    (hp : 0 < D.d.η.toReal) (hs : D.d.η.toReal ≤ W.δ) (S : Member P D) (B : Frame) :
    Result (phase S B) φ (OverlapCylinder.K P) D.d.η.toReal W.C (W.C' φ) :=
  result P D S B φ hp (hs.trans W.small.2) W.one (W.angular D hp hs S B)

end Constants

theorem uniform (P : Preparation p) :
    ∃ W : Constants P, W.δ ∈ Ioc (0:ℝ) 1 ∧ OverlapCylinder.K P * W.δ ≤ 1/8 ∧
      (∀ j, 0 ≤ W.C j) ∧ ∀ φ : CutoffData.Spatial, (∀ j, 0 ≤ W.C' φ j) ∧
      ∀ D : CutoffInput p, 0 < D.d.η.toReal → D.d.η.toReal ≤ W.δ →
        ∀ (S : Member P D) (B : Frame),
          Result (phase S B) φ (OverlapCylinder.K P) D.d.η.toReal W.C (W.C' φ) := by
  obtain ⟨W⟩ := constants P
  exact ⟨W,⟨W.small.1,W.unit⟩,W.smallness,W.nonnegative,fun φ =>
    ⟨W.nonnegative' φ,W.estimates φ⟩⟩

theorem derivatives (a : CutoffData.Choices p) :
    ∃ P : Preparation p, P.dyadic = a.dyadic ∧ ∃ W : Constants P,
      W.δ ∈ Ioc (0:ℝ) 1 ∧ 1 ≤ OverlapCylinder.K P ∧ OverlapCylinder.K P * W.δ ≤ 1/8 ∧
      ∀ (φ : CutoffData.Spatial) (D : CutoffInput p), 0 < D.d.η.toReal → D.d.η.toReal ≤ W.δ →
        ∀ (S : Member P D) (B : Frame),
          Result (phase S B) φ (OverlapCylinder.K P) D.d.η.toReal W.C (W.C' φ) := by
  obtain ⟨P,hP,_⟩ := SelectedStrip.of_cutoff a
  obtain ⟨W⟩ := constants P
  exact ⟨P,hP,W,⟨W.small.1,W.unit⟩,OverlapCylinder.K_one _,W.smallness,W.estimates⟩

end Curvature.Initial.CartesianBuffer
