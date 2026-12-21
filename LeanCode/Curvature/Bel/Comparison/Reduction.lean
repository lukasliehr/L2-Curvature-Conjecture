import Curvature.Bel.Comparison.Quantities

/-!
# Reduction of a signed balance to the comparison windows

Lemma 19.49 (`st:bel:comparison-cuts:balance`). Keep the signed bulk
term until after inserting or dropping each optional face. The lower
face on a retained future cut and the upper face on a past cut are
treated independently.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Comparison
variable {R : Region}

def SignedBound (c : Restrictions R) : Prop :=
  R.energy c.D c.ell + (∑ o : c.Opt, o.val.1.flux o.val.2 c.D) ≤
    R.initialEnergy + (∑ s : c.Low, R.energy c.D s.val) + R.bulk c.D

theorem time_of_signed {t : ℝ} (ht : t ≤ R.final) (h : SignedBound (timeCut R t ht)) :
    R.energy (untilTime R t) t ≤ R.initialEnergy + R.bulk (untilTime R t) ∧
    R.initialEnergy + R.bulk (untilTime R t) ≤ R.initialEnergy + |R.bulk (untilTime R t)| := by
  let c := timeCut R t ht
  have ho : c.optical = none := rfl
  have hl : c.lower = none := rfl
  rw [SignedBound, Restrictions.absent_sum ho, Restrictions.absent_sum hl, add_zero,
    add_zero, time_eq] at h
  exact ⟨h, add_le_add_right (le_abs_self _) _⟩

theorem optical_of_signed (Q : Phase R) (v : ℝ) (h : SignedBound (opticalCut Q v)) :
    Q.flux v (optical Q v) + R.energy (optical Q v) R.final ≤
      R.initialEnergy + R.bulk (optical Q v) := by
  let c := opticalCut Q v
  have ho : c.optical = some (Q,v) := rfl
  have hl : c.lower = none := rfl
  rw [SignedBound, Restrictions.present_sum ho, Restrictions.absent_sum hl, add_zero,
    optical_eq, add_comm] at h
  exact h

theorem plus_of_signed (Q : Phase R) (v s : ℝ) (h : SignedBound (plusCut Q v s)) :
    Q.flux v (plus Q v s) + R.energy (plus Q v s) R.final ≤
      R.initialEnergy + R.energy (plus Q v s) s + R.bulk (plus Q v s) := by
  let c := plusCut Q v s
  have ho : c.optical = some (Q,v) := rfl
  have hl : c.lower = some s := rfl
  rw [SignedBound, Restrictions.present_sum ho, Restrictions.present_sum hl,
    plus_eq, add_comm] at h
  exact h

theorem minus_of_signed (Q : Phase R) (v s : ℝ) (h : SignedBound (minusCut Q v s)) :
    Q.flux v (minus Q v s) + R.energy (minus Q v s) (min s R.final) ≤
      R.initialEnergy + R.bulk (minus Q v s) := by
  let c := minusCut Q v s
  have ho : c.optical = some (Q,v) := rfl
  have hl : c.lower = none := rfl
  rw [SignedBound, Restrictions.present_sum ho, Restrictions.absent_sum hl, add_zero,
    minus_eq, add_comm] at h
  exact h

theorem absolute_bulk {x y : ℝ} {D : Set ChartPoint} (h : x ≤ y + R.bulk D) :
    x ≤ y + |R.bulk D| := h.trans (add_le_add_right (le_abs_self _) _)

end Comparison
end Curvature.Bel
