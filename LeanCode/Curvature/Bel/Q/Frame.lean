import Curvature.Algebra.Estimate

/-!
# Frame data for the Bel–Robinson tensor

Definition 19.9 (`st:bel:Q-def`). The first arguments of the frame
quantities are the electric and magnetic blocks in that order. The
mixed product uses the signs of both contracted spacetime slots.
-/

noncomputable section

namespace Curvature.Bel

open WeylArray

def energy (A D : Block) : ℝ := blockLengthSq A + blockLengthSq D

def flux (A D : Block) (i : Spatial) : ℝ :=
  2 * ∑ m, ∑ n, ∑ r, epsilon i m n * A m r * D n r

def stress (A D : Block) : Block := A * A + D * D

def part (F G : Components) : Components := fun a b c d =>
  ∑ i, ∑ j, sign i * sign j * G b i d j * F a i c j

def quadratic (F G : Components) : Components := part F F + part G G

/-- The diagonal entry in an arbitrary frame, without a trace or symmetry hypothesis. -/
theorem part_time {F : Components} (h : PairSkew F) :
    part F F 0 0 0 0 = blockLengthSq (E F) := by
  simp [part, sum_slots, h.first_diag, h.second_diag, blockLengthSq, E, sq]

theorem quadratic_time {F G : Components} (h : PairSkew F) (k : PairSkew G) :
    quadratic F G 0 0 0 0 = energy (E F) (E G) := by
  simp only [quadratic, Pi.add_apply, part_time h, part_time k, energy]

theorem flux_cyclic (A D : Block) (i : Spatial) :
    flux A D i = 2 * ∑ r, (A (barL i) r * D (barR i) r - A (barR i) r * D (barL i) r) := by
  have h : barL i ≠ barR i := by fin_cases i <;> decide
  have he (m n : Spatial) (x y : ℝ) :
      epsilon i m n * x * y =
        (if m = barL i then if n = barR i then x * y else 0 else 0) -
        (if m = barR i then if n = barL i then x * y else 0 else 0) := by
    by_cases hm : m = barL i
    · subst m; simp [epsilon,h,ite_mul]
    by_cases hn : m = barR i
    · subst m; by_cases he : n = barL i <;> simp [epsilon,Ne.symm h,he]
    simp [epsilon,hm,hn]
  simp only [flux,he,Finset.sum_sub_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end Curvature.Bel
