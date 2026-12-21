import Curvature.Parabolic.Continuation.GraphEquation.Exterior
import Curvature.Parabolic.Graph.CoefficientMap.Derivative

/-!
# The fifth order bounds for the remainder equation

Lemma 21.7(d) (`st:paracont-b:graph-equation`). We estimate all
ordered partials of the same pair as in the pointwise equation.
The sum of the Frobenius and scalar norms is bounded uniformly
in time, location and height.
-/

open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation
set_option synthInstance.maxSize 512

open Graph (Plane Field size deviation)
open Graph.Coefficient (Allowed Source J coeff cost partitionCost direction)
open Sobolev (directional axis)

variable {R lo hi : ℝ} {g k : Field}

theorem coefficients_bound (h : Data R lo hi g k) (hg : deviation g ≤ 1/4)
    {l : List Source} (hl : ∀ x ∈ l, Allowed x) (hn : l.length ≤ 5)
    {w : Source} (hp : ‖direction w‖ ≤ 1) :
    ‖(directional l (coefficients g k) w).1‖ + |(directional l (coefficients g k) w).2| ≤
      cost 5 1 (size 6 g k) := by
  have he : coefficients g k = outputs ∘ coeff ∘ J g k := funext (coefficients_eq h)
  have hh : directional l (coefficients g k) w = outputs (directional l (coeff ∘ J g k) w) := by
    rw [he]
    exact congrFun (Graph.Coefficient.directional_post outputs
      (Graph.Coefficient.composition_smooth h.toData) l) w
  rw [hh]
  have hb := Graph.Coefficient.word_bound (n := 5) h.toData hg le_rfl hl hn hp
  rw [Graph.Coefficient.output_norm] at hb
  refine hb.trans ?_
  have hnon (m : ℕ) : 0 ≤ partitionCost m 1 (size 6 g k) :=
    Graph.Coefficient.partitionCost_nonneg _ zero_le_one (Graph.size_nonneg _ _ _)
  have hc : (1:ℝ) ≤ Nat.choose (l.length+5) 5 := by
    exact_mod_cast (show 1 ≤ Nat.choose (l.length+5) 5 from Nat.choose_pos (by omega))
  refine (le_mul_of_one_le_left (hnon _) hc).trans ?_
  exact Finset.single_le_sum (f := fun m => (Nat.choose (m+5) 5 : ℝ) *
    partitionCost m 1 (size 6 g k)) (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hnon i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- The six Cartesian letters in the order time, horizontal coordinates,
vertical correction and slopes. -/
def letter : Fin 1 ⊕ Fin 2 ⊕ Fin 3 → Source
  | .inl _ => (1,0)
  | .inr (.inl i) => (0,axis i,0)
  | .inr (.inr i) => (0,0,axis i)

theorem letter_allowed (i : Fin 1 ⊕ Fin 2 ⊕ Fin 3) : Allowed (letter i) := by
  rcases i with _|i|i
  · exact Graph.Coefficient.allowed_time
  · exact Graph.Coefficient.allowed_plane i
  · exact Graph.Coefficient.allowed_height i

theorem partials_bound (h : Data R lo hi g k) (hg : deviation g ≤ 1/4)
    (l : List (Fin 1 ⊕ Fin 2 ⊕ Fin 3)) (hn : l.length ≤ 5)
    (s : ℝ) (y : Plane) (ρ : ℝ) (p : Plane) (hp : ‖p‖ ≤ 1) :
    ‖(directional (l.map letter) (coefficients g k) (pack s y ρ p)).1‖ +
      |(directional (l.map letter) (coefficients g k) (pack s y ρ p)).2| ≤
        cost 5 1 (size 6 g k) := by
  refine coefficients_bound h hg ?_ (by simpa using hn) (by rwa [packed_slope])
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact letter_allowed i

end Curvature.Parabolic.Continuation
