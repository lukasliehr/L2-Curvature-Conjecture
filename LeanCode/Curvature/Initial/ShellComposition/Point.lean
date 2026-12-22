import Curvature.Initial.ShellComposition.Estimate

/-!
# Linearized coefficients at an evaluated graph point

The Hessian term does not require more than two extra graph derivatives.
Both the explicit parameter source and the differentiated principal
coefficient retain the small factor provided by the shell estimate.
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

open OverlapSpatial (cost cost_nonneg)
open OverlapCoefficients (Chart)

def linearCost (n : ℕ) (K L : ℝ) :=
  4 * (2^n * cost K L n * K) + cost K L n

structure Point (g k : Field) (i : Local.Rotation.Index) (u : Plane) (r : Event → ℝ)
    (Ω : Set Event) (x : Event) (n : ℕ) (K L η : ℝ) : Prop where
  opened : IsOpen Ω
  inside : x ∈ Ω
  parameter : u ∈ ball (0:Plane) 1
  matrix : ContDiffOn ℝ ∞ (chartA g i) (univ ×ˢ ball (0:Plane) 1)
  source : ContDiffOn ℝ ∞ (chartF g k i) (univ ×ˢ ball (0:Plane) 1)
  small : η ∈ Ioc 0 1
  height : Estimate Ω x (n+2) r (K*η)
  bound : Chart g k i (argument u r x) (n+2) L η
  lower : 0 ≤ K
  outer : 0 ≤ L

namespace Point
variable {g k : Field} {i : Local.Rotation.Index} {u : Plane} {r : Event → ℝ}
    {Ω : Set Event} {x : Event} {n : ℕ} {K L η d : ℝ}
    (h : Point g k i u r Ω x n K L η) {l : List Index}
include h

theorem nonneg : 0 ≤ linearCost n K L := by
  have := cost_nonneg h.lower h.outer n
  have hk := h.lower
  unfold linearCost
  positivity

theorem factor_nonneg (hd : Factor l η d) : 0 ≤ d := by
  rcases hd with rfl|⟨rfl,_⟩
  · exact zero_le_one
  exact h.small.1.le

theorem matrix_estimate (h₂ : l.length ≤ 2) (hd : Factor l η d) (a b : Fin 2) :
    Estimate Ω x n (A g i u r l a b) (cost K L n * d) := by
  have ha := (RicciCoordinates.coord a b).contDiff.comp_contDiffOn h.matrix
  have he : Outer (fun y => chartA g i y a b) (argument u r x) (n+2) L η :=
    ⟨h.bound.matrix a b,h.bound.matrix_explicit a b⟩
  exact ⟨smooth_A h.matrix h.parameter h.opened h.height.smooth l a b,
    mul_nonneg (cost_nonneg h.lower h.outer _) (h.factor_nonneg hd),
    compose_bound h.parameter h.opened h.height.smooth h.inside h.lower h.outer h.small
      h.height.bound ha he h₂ hd⟩

theorem source_estimate (h₂ : l.length ≤ 2) (hd : Factor l η d) :
    Estimate Ω x n (F g k i u r l) (cost K L n * d) :=
  ⟨smooth_F h.source h.parameter h.opened h.height.smooth l,
    mul_nonneg (cost_nonneg h.lower h.outer _) (h.factor_nonneg hd),
    compose_bound h.parameter h.opened h.height.smooth h.inside h.lower h.outer h.small
      h.height.bound h.source ⟨h.bound.source,h.bound.source_explicit⟩ h₂ hd⟩

theorem matrix_le (h₂ : l.length ≤ 2) (hd : Factor l η d) (a b : Fin 2) :
    Estimate Ω x n (A g i u r l a b) (linearCost n K L * d) := by
  have := cost_nonneg h.lower h.outer n
  have hk := h.lower
  exact (h.matrix_estimate h₂ hd a b).enlarge (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (h.factor_nonneg hd))

theorem matrix_free (h₂ : l.length ≤ 2) (a b : Fin 2) :
    Estimate Ω x n (A g i u r l a b) (linearCost n K L) := by
  simpa only [mul_one] using h.matrix_le h₂ (Or.inl rfl : Factor l η 1) a b

theorem principal_term (h₂ : l.length ≤ 2) (hd : Factor l η d) :
    Estimate Ω x n (P g k i u r l) (linearCost n K L * d) := by
  have hh := h.height.enlarge (mul_le_of_le_one_right h.lower h.small.2)
  have he := Estimate.pair h.opened h.inside fun a b => Estimate.mul h.opened h.inside
    (h.matrix_estimate h₂ hd a b) (Estimate.hessian h.opened h.inside hh a b)
  exact (Estimate.add h.opened h.inside he (h.source_estimate h₂ hd)).enlarge
    (le_of_eq (by unfold linearCost; ring))

theorem principal_free (h₂ : l.length ≤ 2) :
    Estimate Ω x n (P g k i u r l) (linearCost n K L) := by
  simpa only [mul_one] using h.principal_term h₂ (Or.inl rfl : Factor l η 1)

theorem linear (b : Word) (hb : b.length ≤ n) :
    (∀ a c, |jet b (fun y => principal g i u r y a c) x| ≤ linearCost n K L) ∧
    (∀ a, |jet b (fun y => drift g k i u r y a) x| ≤ linearCost n K L) ∧
    |jet b (zeroth g k i u r) x| ≤ linearCost n K L ∧
    ∀ j, |jet b (first g k i u r j) x| ≤ linearCost n K L * η :=
  ⟨fun a c => (h.matrix_free (l := []) (by simp) a c).bound b hb,
    fun a => (h.principal_free (l := [.inl (some a)]) (by simp)).bound b hb,
    (h.principal_free (l := [.inl none]) (by simp)).bound b hb,
    fun j => (h.principal_term (l := [.inr j]) (by simp)
      (Or.inr ⟨rfl,j,by simp⟩)).bound b hb⟩

end Point

end Curvature.Initial.ShellComposition
