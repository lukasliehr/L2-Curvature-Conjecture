import Curvature.Initial.ShellComposition.Point

/-!
# The second angular source

The parameter derivative of every linear coefficient is small after
adding the graph variation. At second order the Hessian terms and
the zeroth and first order terms are bounded separately. Both orders
of the angular cross term are included in these formulas.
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

def vary (n : ℕ) (C Y : ℝ) :=
  C + 3 * (2^n * C * Y) + 4 * (2^n * C * Y)

theorem vary_nonneg (n : ℕ) {C Y : ℝ} (hc : 0 ≤ C) (hy : 0 ≤ Y) : 0 ≤ vary n C Y := by
  unfold vary
  positivity

namespace Point
variable {g k : Field} {i : Local.Rotation.Index} {u : Plane} {r v w : Event → ℝ}
    {Ω : Set Event} {x : Event} {n : ℕ} {K L η Y : ℝ}
    (h : Point g k i u r Ω x n K L η) {l : List Index}
    (hw : Estimate Ω x (n+2) w (Y*η))

local notation "C" => linearCost n K L

include h hw

theorem variation_matrix (hy : 0 ≤ Y) (j a b : Fin 2) :
    Estimate Ω x n (variationA g i u r [] j w a b) (vary n C Y * η) := by
  have ha := h.matrix_le (l := [.inr j]) (by simp) (Or.inr ⟨rfl,j,by simp⟩) a b
  have hb := Estimate.entries h.opened h.inside fun o =>
    Estimate.mul h.opened h.inside (h.matrix_free (l := [.inl o]) (by simp) a b)
      (Estimate.column h.opened h.inside hw o)
  refine (Estimate.add h.opened h.inside ha hb).enlarge ?_
  have hc := h.nonneg
  have he := h.small.1
  unfold vary
  rw [add_mul _ (4 * _)]
  exact (le_of_eq (by ring)).trans (le_add_of_nonneg_right (by positivity))

theorem variation_principal (h₁ : l.length ≤ 1) (j : Fin 2) :
    Estimate Ω x n (variationP g k i u r l j w) (vary n C Y * η) := by
  have ha := h.principal_term (l := .inr j :: l) (by simp; omega) (Or.inr ⟨rfl,j,by simp⟩)
  have hb := Estimate.entries h.opened h.inside fun o =>
    Estimate.mul h.opened h.inside (h.principal_free (l := .inl o :: l) (by simp; omega))
      (Estimate.column h.opened h.inside hw o)
  have hd := Estimate.pair h.opened h.inside fun a b =>
    Estimate.mul h.opened h.inside (h.matrix_free (l := l) (by omega) a b)
      (Estimate.hessian h.opened h.inside hw a b)
  exact (Estimate.add h.opened h.inside (Estimate.add h.opened h.inside ha hb) hd).enlarge
    (le_of_eq (by unfold vary; ring))

theorem quadratic (hy : 0 ≤ Y) (hv : Estimate Ω x (n+2) v (Y*η)) (j a : Fin 2) :
    Estimate Ω x n (second g k i u r j a v w) (vary n (vary n C Y) Y * η) := by
  have hu : vary n C Y * η ≤ vary n C Y :=
    mul_le_of_le_one_right (vary_nonneg n h.nonneg hy) h.small.2
  have ha := h.variation_principal hw (l := [.inr j]) (by simp) a
  have hb := Estimate.entries h.opened h.inside fun o =>
    Estimate.mul h.opened h.inside
      ((h.variation_principal hw (l := [.inl o]) (by simp) a).enlarge hu)
      (Estimate.column h.opened h.inside hv o)
  have hd := Estimate.pair h.opened h.inside fun b c =>
    Estimate.mul h.opened h.inside ((h.variation_matrix hw hy a b c).enlarge hu)
      (Estimate.hessian h.opened h.inside hv b c)
  exact (Estimate.add h.opened h.inside (Estimate.add h.opened h.inside ha hb) hd).enlarge
    (le_of_eq (by unfold vary; ring))

end Point

end Curvature.Initial.ShellComposition
