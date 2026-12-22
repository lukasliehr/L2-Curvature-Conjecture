import Curvature.Initial.ShellComposition.Quadratic
import Curvature.Initial.OverlapSpatial
import Curvature.Initial.OverlapCoefficients.Chart
import Curvature.Initial.ShellEquation.Charts

/-!
# Mixed coefficient and source estimates on the selected shell

For `st:a19-angular-cap:collar`, first use the common spatial threshold
on the half-radius cylinder. On the quarter-radius cylinder the available
bounds for the first angular variations control the second source.
Neither step requires any new smallness condition.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ShellComposition
open Parabolic.Graph (Field Ambient Label Plane)
open Parabolic.Interior (Event Q D)
open Parabolic.Interior.Mixed (Letter Word jet clocks order)
open OverlapCoefficients (Domain chartA chartF)
open OverlapCylinder (ℓ ell_pos)
open RicciCoordinates (Mat)
open Sobolev (directional axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Annulus (Parameters CutoffInput)
open Extension.Classical (Setup)
open SelectedStrip (Preparation)
open ShellEquation (Ω)
open OverlapCylinder (K Cylinder)
open Parabolic.Interior.Mixed (budget budget_nonneg budget_le)
open OverlapCoefficients (L L_one)

variable {c : Extension.Classical.Choices} {a : Setup c} {p : Parameters a}

def constant (P : Preparation p) (n : ℕ) :=
  linearCost n (OverlapSpatial.constant P (n+2)) (L p (n+2))

def secondCost (P : Preparation p) (V : ℕ → ℝ) (n : ℕ) :=
  let Y := budget V (n+2)
  vary n (vary n (constant P n) Y) Y

def Controls (P : Preparation p) (d : CutoffInput p) (i : Local.Rotation.Index)
    (u : Plane) (r : Event → ℝ) (z : Event) :=
  ∀ n : ℕ, ∀ x ∈ Q z (ℓ/2), Point d.g d.k i u r Ω x n
    (OverlapSpatial.constant P (n+2)) (L p (n+2)) d.d.η.toReal

theorem controls (P : Preparation p) (d : CutoffInput p) (hpos : 0 < d.d.η.toReal)
    (hs : d.d.η.toReal ≤ OverlapSpatial.threshold P)
    (U : Strip.Uniform d.d.η.toReal P.D₀ P.CL P.CG d.g d.k)
    (i : Local.Rotation.Index) {u : Plane} (hu : u ∈ RotationCharts.coords i)
    (hR : (RotationCharts.Q i u)ᵀ * RotationCharts.Q i u = 1) {z : Event}
    (hz : Cylinder (U.member _ hR).graph.solution.f (K P) d.d.η.toReal z) :
    Controls P d i u (fun x => ShellAngular.r U i x u) z := by
  have hb := RotationCharts.coords_inside i hu
  rw [ShellAngular.r_eq U i hb]
  intro n x hx
  have ht := hs.trans (OverlapSpatial.cylinder_threshold P)
  have hc := hs.trans (OverlapSpatial.coefficient_threshold P)
  have hh := OverlapCylinder.estimate P d ht U hR
  have hx' := Parabolic.Interior.subset z (half_pos ell_pos).le (half_le_self ell_pos.le) hx
  have hu' := zero_le_one.trans (OverlapSpatial.constant_one P (n+2))
  refine ⟨ShellEquation.opened,hz.interior hx',hb,ShellEquation.smooth_chartA U i,
    ShellEquation.smooth_chartF U i,⟨hpos,hc.trans (OverlapCoefficients.threshold_mem p).2⟩,
    ⟨(OverlapSpatial.graph hh).smooth,mul_nonneg hu' hpos.le,
      OverlapSpatial.estimate P d hpos hs U hR hz (n+2) hx⟩,?_,hu',
    zero_le_one.trans (L_one p (n+2))⟩
  obtain ⟨hl,hr,hp⟩ := hz.evaluated hh hx'
  refine OverlapCoefficients.estimate d hc i hu
    (z := (OverlapSpatial.graph hh).graph x) ⟨hl,hr⟩ ?_ (n+2)
  exact (congrArg (fun y : Plane => ‖y‖) (hh.D_eq (hz.box_subset hx'))).trans_le hp

variable {P : Preparation p} {d : CutoffInput p} {i : Local.Rotation.Index}
    {u : Plane} {r v w : Event → ℝ} {z : Event} {V : ℕ → ℝ}
    (H : Controls P d i u r z)

include H

theorem elliptic (x : Event) (hx : x ∈ Q z (ℓ/2)) :
    Parabolic.Interior.Elliptic (principal d.g i u r x) :=
  (H 0 x hx).bound.elliptic

theorem linear (n : ℕ) (l : Word) (hl : l.length ≤ n) (x : Event) (hx : x ∈ Q z (ℓ/2)) :
    (∀ a b, |jet l (fun y => principal d.g i u r y a b) x| ≤ constant P n) ∧
    (∀ a, |jet l (fun y => drift d.g d.k i u r y a) x| ≤ constant P n) ∧
    |jet l (zeroth d.g d.k i u r) x| ≤ constant P n ∧
    ∀ j, |jet l (first d.g d.k i u r j) x| ≤ constant P n * d.d.η.toReal :=
  (H n x hx).linear l hl

theorem quadratic (hv : ContDiffOn ℝ ∞ v Ω) (hw : ContDiffOn ℝ ∞ w Ω)
    (hvb : ∀ l : Word, ∀ x ∈ Q z (ℓ/4), |jet l v x| ≤ V l.length * d.d.η.toReal)
    (hwb : ∀ l : Word, ∀ x ∈ Q z (ℓ/4), |jet l w x| ≤ V l.length * d.d.η.toReal)
    (j a : Fin 2) (l : Word) (x : Event) (hx : x ∈ Q z (ℓ/4)) :
    |jet l (second d.g d.k i u r j a v w) x| ≤ secondCost P V l.length * d.d.η.toReal := by
  have hx' := Parabolic.Interior.subset z (by norm_num [ℓ] : 0 ≤ ℓ/4)
    (by norm_num [ℓ] : ℓ/4 ≤ ℓ/2) hx
  have h := H l.length x hx'
  have hy := budget_nonneg V (l.length+2)
  have he := h.small.1.le
  exact (h.quadratic (Y := budget V (l.length+2)) (w := w) (v := v)
    ⟨hw,mul_nonneg hy he,fun b hb => (hwb b x hx).trans
      (mul_le_mul_of_nonneg_right (budget_le V hb) he)⟩ hy
    ⟨hv,mul_nonneg hy he,fun b hb => (hvb b x hx).trans
      (mul_le_mul_of_nonneg_right (budget_le V hb) he)⟩ j a).bound l le_rfl

end Curvature.Initial.ShellComposition
