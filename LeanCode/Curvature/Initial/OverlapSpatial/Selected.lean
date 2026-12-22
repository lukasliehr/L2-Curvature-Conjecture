import Curvature.Initial.OverlapSpatial.Graph
import Curvature.Initial.OverlapSpatial.Time
import Curvature.Initial.OverlapCoefficients.Spatial.Defs

/-!
# The spatial test for each rotated selected strip

The shell estimates are needed only at the actual graph arguments.
The flat zeroth order source contributes the square of the slope.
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

def enlarge (M : ℝ) (Λ : ℕ → ℝ) (n : ℕ) := Λ n + M

theorem enlarge_one (hm : 1 ≤ M) (hl : ∀ i, 1 ≤ Λ i) (n : ℕ) :
    1 ≤ enlarge M Λ n :=
  (hl n).trans (le_add_of_nonneg_right (zero_le_one.trans hm))

section
variable {f v : Label → ℝ} {g k : Field} (H : Result f v M η)

def problem (eq : (graph H).Equation (A g) (F g k)) (hz : Cylinder f M η z)
    (hp : η ∈ Ioc 0 1) (hm : 1 ≤ M)
    (hcoeff : ∀ x ∈ Q z ℓ, ∀ n : ℕ, OverlapCoefficients.Spatial g k ((graph H).graph x) n (Λ n) η) :
    Problem M (enlarge M Λ) where
  p := graph H
  A := A g
  F := F g k
  z := z
  η := η
  size := hp
  equation := eq
  inside := hz.interior
  elliptic x hx := (hcoeff x hx 0).elliptic
  value _ hx := H.value (hz.box_subset hx)
  slope x hx := by
    rw [show (graph H).r = remainder f from rfl,H.D_eq (hz.box_subset hx)]
    exact H.gradient (hz.box_subset hx)
  coefficients x hx n := by
    have hc := hcoeff x hx n
    have hl : Λ n ≤ enlarge M Λ n := le_add_of_nonneg_right (zero_le_one.trans hm)
    have hl' := mul_le_mul_of_nonneg_right hl hp.1.le
    refine ⟨fun i hi => (hc.matrix i hi).trans hl,fun i hi => (hc.source i hi).trans hl,
      fun i hi hi' => (hc.pure i hi hi').trans hl',fun l h => ?_⟩
    cases l with
    | nil =>
      refine hc.value.trans ?_
      rw [enlarge,add_mul]
      refine add_le_add le_rfl ?_
      change ‖D (remainder f) x‖ ^ 2 ≤ _
      rw [H.D_eq (hz.box_subset hx),sq]
      have h₁ := H.gradient (hz.box_subset hx)
      exact (mul_le_of_le_one_left (norm_nonneg _) (h₁.trans (H.small.trans (by norm_num)))).trans h₁
    | cons i l => exact (hc.explicit _ h (by simp)).trans hl'

end

def input (P : Preparation p) (d : CutoffInput p) (hpos : 0 < d.d.η.toReal)
    (hs : d.d.η.toReal ≤ OverlapCylinder.threshold P) (hu : d.d.η.toReal ≤ 1)
    (U : Uniform d.d.η.toReal P.D₀ P.CL P.CG d.g d.k)
    (hR : Rᵀ*R = 1) (hz : Cylinder (U.member R hR).graph.solution.f (K P) d.d.η.toReal z)
    (hc : ∀ y : SpatialRemainders.Source,
      5/8 < ‖OverlapCoefficients.position y‖ ∧ ‖OverlapCoefficients.position y‖ < 2 →
      ‖y.2.2‖ ≤ 1/2 → ∀ n,
        OverlapCoefficients.Spatial (rotate R d.g) (rotate R d.k) y n (Λ n) d.d.η.toReal) :
    Problem (K P) (enlarge (K P) Λ) := by
  let V := U.member R hR
  let H := OverlapCylinder.estimate P d hs U hR
  have he := equation V.graph V.later (Local.rotate_smooth R U.local_data.metric)
    (Local.rotate_smooth R U.local_data.tensor)
    (Local.rotate_positive hR U.local_data.positive) (Local.rotate_symm U.local_data.symm R) H
  refine problem (g := rotate R d.g) (k := rotate R d.k) H he hz ⟨hpos,hu⟩ (K_one P) ?_
  intro x hx n
  obtain ⟨h₁,h₂,h₃⟩ := hz.evaluated H hx
  refine hc ((graph H).graph x) ⟨h₁,h₂⟩ ?_ n
  change ‖D (remainder V.graph.solution.f) x‖ ≤ 1/2
  rw [H.D_eq (hz.box_subset hx)]
  exact h₃

end Curvature.Initial.OverlapSpatial
