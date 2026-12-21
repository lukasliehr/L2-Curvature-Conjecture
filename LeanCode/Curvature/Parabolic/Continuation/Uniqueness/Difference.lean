import Curvature.Parabolic.Continuation.Uniqueness.Path
import Curvature.Parabolic.Continuation.Uniqueness.Coefficients

/-!
# Comparing two graphs on a common compact strip

Subtract the two equations with the inverse metric of the first
graph as principal part. Only the second graph supplies a Hessian
in the remaining product.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Continuation.Uniqueness

open Graph (Plane Field Label slope hessian rhs strip)
set_option maxHeartbeats 320000

theorem estimate (P Q U V : RicciCoordinates.Mat 2) (c d : ℝ)
    {B L E : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hV : ∀ i j, |V i j| ≤ B) (hP : ∀ i j, |P i j - Q i j| ≤ L*E)
    (hc : |c-d| ≤ L*E) :
    |((∑ i, ∑ j, P i j * U i j) + c) - ((∑ i, ∑ j, Q i j * V i j) + d) -
      ∑ i, ∑ j, P i j * (U i j - V i j)| ≤ (1 + L + 4*L*B) * E := by
  have he : ((∑ i, ∑ j, P i j * U i j) + c) - ((∑ i, ∑ j, Q i j * V i j) + d) -
      (∑ i, ∑ j, P i j * (U i j - V i j)) =
      (∑ i, ∑ j, (P i j - Q i j) * V i j) + (c-d) := by
    simp only [Fin.sum_univ_two]
    ring
  rw [he]
  refine (abs_add_le ..).trans ((add_le_add (show |∑ i, ∑ j, (P i j - Q i j) * V i j| ≤
    ∑ _i : Fin 2, ∑ _j : Fin 2, L*E*B from ?_) hc).trans ?_)
  · refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [abs_mul]
    exact mul_le_mul (hP i j) (hV i j) (abs_nonneg _) (mul_nonneg hL hE)
  · simp only [Fin.sum_univ_two]
    linarith only [hE]

variable {R lo hi a b : ℝ} {g k : Field} {J I : Set ℝ}
    (h : Data R lo hi g k) (p : Path J) (q : Path I)

def Solves (g k : Field) (p : Path J) (a b : ℝ) :=
  ∀ t ∈ Icc a b, ∀ y, HasDerivWithinAt (fun s => p.height (s,y))
    (rhs g k p.height (t,y)) (Icc a b) t

theorem time (hp : Solves g k p a b) {t : ℝ} (ht : t ∈ Icc a b) (y : Plane) :
    HasDerivWithinAt (fun s => p.remainder (s,y))
      (remainderRhs g k p.remainder (t,y)) (Icc a b) t := by
  rw [← path_remainder p,remainder_rhs]
  exact (hp t ht y).sub (hasDerivAt_id' t).hasDerivWithinAt

def principal (g : Field) (p : Path J) (w : Label) :=
  A g w.1 w.2 (p.remainder w) (slope p.remainder w)

def diff (p : Path J) (q : Path I) (w : Label) := p.remainder w - q.remainder w

def velocity (g k : Field) (p : Path J) (q : Path I) (w : Label) :=
  remainderRhs g k p.remainder w - remainderRhs g k q.remainder w

include h in
theorem comparison_data (hab : a < b) (hp : Icc a b ⊆ J) (hq : Icc a b ⊆ I)
    (hep : Solves g k p a b) (heq : Solves g k q a b)
    (h₀ : ∀ y, p.height (a,y) = q.height (a,y)) :
    ∃ K : ℝ, Barrier.Data a b K 0 0 univ (diff p q) (velocity g k p q) (principal g p) := by
  obtain ⟨B,hB,hpB⟩ := path_bounds p hab hp
  obtain ⟨D,hD,hqD⟩ := path_bounds q hab hq
  obtain ⟨L,hL,hcoeff⟩ := uniform h a b (B+D)
  have hc (t : ℝ) (ht : t ∈ Icc a b) (y : Plane) :=
    hcoeff t ht y _ _ _ _ ((hpB _ ht y).1.trans (le_add_of_nonneg_right hD))
      ((hqD _ ht y).1.trans (le_add_of_nonneg_left hB))
      ((hpB _ ht y).2.1.trans (le_add_of_nonneg_right hD))
      ((hqD _ ht y).2.1.trans (le_add_of_nonneg_left hB))
  have hl : 0 ≤ 4*L*D := by positivity
  refine ⟨1 + L + 4*L*D,hab,isOpen_univ,by linarith only [hl,hL],le_rfl,le_rfl,
    ⟨B+D,?_⟩,?_,?_,?_,?_,fun _ _ y hy => (hy (mem_univ y)).elim,
    fun _ _ _ _ => positive_A h _ _ _ _,?_,?_⟩
  · intro t ht y
    exact (abs_sub _ _).trans (add_le_add (hpB t ht y).1 (hqD t ht y).1)
  · exact ((p.restrict hp).joint hab).continuousOn.sub ((q.restrict hq).joint hab).continuousOn
  · intro t ht
    exact (slice p (hp ht)).sub (slice q (hq ht))
  · intro t ht y
    exact (time p hep ht y).sub (time q heq ht y)
  · intro y
    exact sub_eq_zero.mpr (add_left_cancel (show a + p.remainder (a,y) =
      a + q.remainder (a,y) from h₀ y))
  · intro t ht y _ i j
    exact ((hc t ht y).1 i j).trans (by linarith only [hl])
  · intro t ht y _
    unfold velocity principal remainderRhs diff
    simp only [difference_slope p q (hp ht) (hq ht),difference_hessian p q (hp ht) (hq ht)]
    exact estimate _ _ _ _ _ _ hL (by positivity)
      (hqD _ ht y).2.2 (hc t ht y).2.1 (hc t ht y).2.2

end Curvature.Parabolic.Continuation.Uniqueness
