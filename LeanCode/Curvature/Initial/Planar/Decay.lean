import Curvature.Initial.GraphTail.Leaf

/-!
# Fourth-order decay on the plane

The weight in the two Cartesian inequalities of Part 8 is the
same integrable majorant used for graph tails. Constants here
can be chosen separately for every component and derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Planar
open Parabolic.Graph (Plane)
open Sobolev (axis)
open GraphTail (tail tail_pos tail_le tail_integrable)

def D (i : Fin 2) (f : Plane → ℝ) (x : Plane) := fderiv ℝ f x (axis i)

structure Fast (f : Plane → ℝ) : Prop where
  continuous : Continuous f
  decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * tail x

namespace Fast
variable {f g : Plane → ℝ}

theorem of_bound (hc : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C * tail x) : Fast f :=
  ⟨hc,|C|,abs_nonneg _,fun x => (hb x).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (tail_pos _).le)⟩

theorem integrable (h : Fast f) : Integrable f := by
  obtain ⟨C,_,hb⟩ := h.decay
  exact (tail_integrable.const_mul C).mono' h.continuous.aestronglyMeasurable
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))

theorem mul (h : Fast f) (k : Fast g) : Fast (fun x => f x * g x) := by
  obtain ⟨A,hA,hf⟩ := h.decay
  obtain ⟨B,hB,hg⟩ := k.decay
  refine ⟨h.continuous.mul k.continuous,A*B,mul_nonneg hA hB,fun x => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul ((hf x).trans (mul_le_of_le_one_right hA (tail_le x))) (hg x)
    (abs_nonneg _) hA

theorem sq (h : Fast f) : Fast (fun x => f x ^ 2) := by
  simpa only [pow_two] using h.mul h

theorem mem (h : Fast f) : MemLp f 2 volume :=
  (memLp_two_iff_integrable_sq h.continuous.aestronglyMeasurable).mpr h.sq.integrable

end Fast
end Curvature.Initial.Planar
