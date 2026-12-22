import Curvature.Initial.OverlapSpatial.Selected
import Curvature.Initial.OverlapCoefficients.Spatial

/-!
# Uniform mixed graph derivatives on the smaller overlap cylinder

Lemma `st:fd096-2:overlap-spatial`. The threshold is chosen before the
order. The conclusion is valid for any orthogonal pair of horizontal
axes at the direction, including the prescribed compact chart choices.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.OverlapSpatial
open Parabolic.Graph (Field Ambient Label Plane Φ point slope strip horizontal vertical)
open Parabolic.Continuation (remainder)
open Parabolic.Interior (Event Q D)
open Parabolic.Interior.Mixed (jet Word)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Continuity (times box Prefix)
open Extension.Classical (Setup Matrix3)
open Strip (Uniform)
open StripSelection (Frame phase)
open SelectedStrip (Preparation)
open OverlapCoefficients (A F Spatial)
open OverlapCylinder (ℓ K K_one Result Cylinder shell center)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {a : Setup c} {p : Parameters a}
    {R : Matrix3} {Λ : ℕ → ℝ} {M η : ℝ} {z : Event}

open OverlapCoefficients (L L_one)

variable (P : Preparation p)

private theorem choice :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ n : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ h : Problem (K P) (enlarge (K P) (L p)), h.η ≤ δ →
      ∀ x ∈ Q h.z (ℓ/2), ∀ l : Word, l.length ≤ n → |jet l h.p.r x| ≤ C * h.η :=
  mixed (K_one P) (enlarge_one (K_one P) (L_one p))

def threshold :=
  min (OverlapCylinder.threshold P) (min (OverlapCoefficients.threshold p) (choice P).choose)

def constant (n : ℕ) := ((choice P).choose_spec.2 n).choose

theorem constant_one (n : ℕ) : 1 ≤ constant P n :=
  ((choice P).choose_spec.2 n).choose_spec.1

theorem threshold_mem : threshold P ∈ Ioc (0:ℝ) P.threshold :=
  ⟨lt_min (OverlapCylinder.threshold_mem P).1
      (lt_min (OverlapCoefficients.threshold_mem p).1 (choice P).choose_spec.1.1),
    (min_le_left ..).trans (OverlapCylinder.threshold_mem P).2⟩

theorem cylinder_threshold : threshold P ≤ OverlapCylinder.threshold P := min_le_left ..

theorem coefficient_threshold : threshold P ≤ OverlapCoefficients.threshold p :=
  (min_le_right ..).trans (min_le_left ..)

variable (d : CutoffInput p) (hpos : 0 < d.d.η.toReal) (hs : d.d.η.toReal ≤ threshold P)
    (U : Uniform d.d.η.toReal P.D₀ P.CL P.CG d.g d.k)
    (hR : Rᵀ*R = 1) (hz : Cylinder (U.member R hR).graph.solution.f (K P) d.d.η.toReal z)

include hpos hs hR hz

theorem estimate (n : ℕ) {x : Event} (hx : x ∈ Q z (ℓ/2)) (l : Word) (hl : l.length ≤ n) :
    |jet l (remainder (U.member R hR).graph.solution.f) x| ≤ constant P n * d.d.η.toReal := by
  have hc := hs.trans (coefficient_threshold P)
  let t := input (Λ := L p) P d hpos (hs.trans (cylinder_threshold P))
    (hc.trans (OverlapCoefficients.threshold_mem p).2) U hR hz
    (fun _ hx hp => OverlapCoefficients.spatial d hc hR hx hp)
  have he : d.d.η.toReal ≤ (choice P).choose :=
    hs.trans ((min_le_right ..).trans (min_le_right ..))
  exact ((choice P).choose_spec.2 n).choose_spec.2 t he x hx l hl

theorem full (n : ℕ) {x : Event} (hx : x ∈ Q z (ℓ/2)) :
    ‖Parabolic.Interior.Mixed.full n (remainder (U.member R hR).graph.solution.f) x‖ ≤
      (Fintype.card (Fin n → Parabolic.Interior.Mixed.Letter) : ℝ) *
        (constant P n * d.d.η.toReal) :=
  Parabolic.Interior.Mixed.full_bound (estimate P d hpos hs U hR hz n hx)

omit hz in
theorem shell_estimate (B : Frame) {w : Sphere}
    (hw : euclideanOperator R (Sobolev.axis 2) = w.val)
    {x : Ambient} (hx : x ∈ shell) (n : ℕ)
    {q : Event} (hq : q ∈ Q (center (phase U B) w R x) (ℓ/2)) (l : Word)
    (hl : l.length ≤ n) :
    |jet l (remainder (U.member R hR).graph.solution.f) q| ≤ constant P n * d.d.η.toReal :=
  estimate P d hpos hs U hR
    (OverlapCylinder.cylinder P d (hs.trans (cylinder_threshold P)) U B hR hw hx) n hq l hl

end Curvature.Initial.OverlapSpatial
