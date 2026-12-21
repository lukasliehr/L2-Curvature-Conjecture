import Curvature.Parabolic.Continuation.Uniqueness.Difference
import Curvature.Parabolic.Continuation.Barrier

/-!
# Uniqueness on the common graph interval

Lemma `st:paracont-b:uniqueness`. The comparison applies to any
common compact subinterval, including the two boundary slices.
For a half-open interval the right endpoint may be infinite.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Continuation

open Graph (Plane Field Label rhs strip)

variable {R lo hi : ℝ} {g k : Field} (h : Data R lo hi g k)
include h

theorem Path.unique_on {J I : Set ℝ} (p : Path J) (q : Path I) {a b : ℝ}
    (hp : Icc a b ⊆ J) (hq : Icc a b ⊆ I)
    (hep : ∀ t ∈ Icc a b, ∀ y, HasDerivWithinAt (fun s => p.height (s,y))
      (rhs g k p.height (t,y)) (Icc a b) t)
    (heq : ∀ t ∈ Icc a b, ∀ y, HasDerivWithinAt (fun s => q.height (s,y))
      (rhs g k q.height (t,y)) (Icc a b) t)
    (h₀ : ∀ y, p.height (a,y) = q.height (a,y)) :
    EqOn p.height q.height (strip (Icc a b)) := by
  rintro ⟨t,y⟩ ⟨ht,_⟩
  change t ∈ Icc a b at ht
  rcases ht.1.eq_or_lt with he|ha
  · subst t
    exact h₀ y
  obtain ⟨K,hK⟩ := Uniqueness.comparison_data h p q (ha.trans_le ht.2) hp hq hep heq h₀
  have hw := hK.comparison ht y
  rw [zero_mul,zero_mul,abs_nonpos_iff] at hw
  exact congrArg (t + ·) (sub_eq_zero.mp hw)

theorem Solution.unique {a : ℝ} {S T : WithTop ℝ} (p : Solution g k a S)
    (q : Solution g k a T) (h₀ : ∀ y, p.f (a,y) = q.f (a,y)) :
    EqOn p.f q.f (strip (domain a (min S T))) := by
  rintro ⟨t,y⟩ ⟨ht,_⟩
  obtain ⟨hS,hT⟩ := lt_min_iff.mp ht.2
  have hp : Icc a t ⊆ domain a S := fun _ hz => ⟨hz.1,(WithTop.coe_le_coe.mpr hz.2).trans_lt hS⟩
  have hq : Icc a t ⊆ domain a T := fun _ hz => ⟨hz.1,(WithTop.coe_le_coe.mpr hz.2).trans_lt hT⟩
  exact Path.unique_on h p.path q.path hp hq
    (fun s hs z => (p.time_derivative (hp hs) z).mono hp)
    (fun s hs z => (q.time_derivative (hq hs) z).mono hq) h₀
    (show (t,y) ∈ strip (Icc a t) from ⟨right_mem_Icc.mpr ht.1,mem_univ _⟩)

end Curvature.Parabolic.Continuation
