import Curvature.Einstein.State.Uniform
import Curvature.Einstein.StateEquation

/-!
# Weighted bounds on a family of spacetime jets

For `st:fe001-1:waves`, fix only the spatial order and its bound.
A sample records the solution and the evaluation point. At low weight
we keep a uniform bound as well as a pointwise multiple of the spatial
jet length. A product at weight at most p+1 has at most one factor of
weight at least p, since p is at least two.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator ContDiff Topology

noncomputable section

namespace Curvature.Einstein.EndWaves.Ambient
open Iteration (Uniform Domain openSlab isOpen_openSlab inSpacetime metricField)
open Reduction (E State)

structure Sample (p : ℕ) (M : ℝ) where
  order : 2 ≤ p
  lower : 1 ≤ M
  T : ℝ
  R : ℝ
  C : ℕ → ℕ → ℝ
  initial : Domain → E
  velocity : Domain → E
  G : Iteration.Field E
  U : Iteration.Field State
  solution : Uniform 4 T R C initial velocity G U
  z : X
  mem : z ∈ openSlab T
  size : Iteration.size p (U (z 0)) ≤ M

abbrev Family (p : ℕ) (M : ℝ) (V : Type*) := Sample p M → X → V

variable {p n m : ℕ} {M : ℝ} {V W Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- At positive weight, control by a single copy of the majorant.
Weight zero permits smooth coefficients. -/
def Bound (Z : Sample p M → ℝ) (n : ℕ) (F : Family p M V) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s, (n < p → ‖F s s.z‖ ≤ C) ∧
    (0 < n → n ≤ p+1 → ‖F s s.z‖ ≤ C * Z s)

variable {Z : Sample p M → ℝ} {F G : Family p M V} {H : Family p M W}

omit [NormedSpace ℝ V] in
theorem Bound.congr (hf : Bound Z n F) (he : ∀ s, F s s.z = G s s.z) : Bound Z n G := by
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,fun s => by rw [← he]; exact h s⟩

omit [NormedSpace ℝ V] in
theorem Bound.zero (Z : Sample p M → ℝ) (n : ℕ) : Bound Z n (fun _ _ => (0 : V)) :=
  ⟨0,le_rfl,fun _ => by simp⟩

omit [NormedSpace ℝ V] in
theorem Bound.add (hf : Bound Z n F) (hg : Bound Z n G) :
    Bound Z n (fun s z => F s z + G s z) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,fun s => ⟨fun hn => ?_,fun hn hn' => ?_⟩⟩
  · exact (norm_add_le _ _).trans (add_le_add ((h s).1 hn) ((k s).1 hn))
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((h s).2 hn hn') ((k s).2 hn hn'))

theorem Bound.map (hf : Bound Z n F) (L : V →L[ℝ] W) :
    Bound Z n (fun s z => L (F s z)) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨‖L‖*C,by positivity,fun s => ⟨fun hn => ?_,fun hn hn' => ?_⟩⟩
  · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((h s).1 hn) (norm_nonneg _))
  · rw [mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((h s).2 hn hn') (norm_nonneg _))

theorem Bound.bilinear (hf : Bound Z n F) (hh : Bound Z m H) (B : V →L[ℝ] W →L[ℝ] Y) :
    Bound Z (n+m) (fun s z => B (F s z) (H s z)) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hh
  refine ⟨‖B‖*C*D,by positivity,fun s => ⟨fun hn => ?_,fun hn hn' => ?_⟩⟩
  · exact B.le_of_opNorm₂_le_of_le le_rfl ((h s).1 (by omega)) ((k s).1 (by omega))
  · have hp := s.order
    by_cases h₁ : 0 < n ∧ m < p
    · refine (B.le_of_opNorm₂_le_of_le le_rfl ((h s).2 h₁.1 (by omega)) ((k s).1 h₁.2)).trans_eq ?_
      ring
    · refine (B.le_of_opNorm₂_le_of_le le_rfl ((h s).1 (by omega)) ((k s).2 (by omega) (by omega))).trans_eq ?_
      ring

end Curvature.Einstein.EndWaves.Ambient
