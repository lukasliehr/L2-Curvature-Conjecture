import Curvature.Parabolic.Continuation.Sobolev.Jets
import Curvature.Parabolic.Continuation.Sobolev.Integer
import Curvature.Parabolic.Pointwise.Evaluation

/-!
# Pointwise time jets at each Sobolev order

For `st:paracont-b:sobolev-identification`, restriction of the
constant family to the zero parameter identifies every derivative
with the actual derivative of the slice representative.
-/

open Filter MeasureTheory Set
noncomputable section

namespace Curvature.Parabolic.Continuation.Path

open Graph (Plane Label strip)
open Sobolev (Domain)

variable {a b : ℝ} (p : Path (Icc a b)) (hab : a < b)

def classicalTime (l : ℕ) (z : Label) : ℝ :=
  iteratedDerivWithin l (fun s => p.remainder (s,z.2)) (Icc a b) z.1

include hab in
theorem classicalTime_jet (y : Plane) :
    Time.IsJet (Icc a b) ⊤ (fun t => p.remainder (t,y))
      (fun l t => p.classicalTime l (t,y)) := by
  have he (l : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
      p.classicalTime l (t,y) = (p.family hab).timeValue l (0,t,y) := by
    refine Eq.trans ?_ ((p.family hab).time_eq (mem_univ (0 : Domain 0)) y l ht)
    exact iteratedDerivWithin_congr
      (fun s hs => (p.family_value hab (w := (s,y)) ⟨hs,mem_univ _⟩).symm) ht
  have hj := (p.family hab).time_jet (mem_univ (0 : Domain 0)) y
  refine ⟨?_,fun l hl => (hj.continuous l hl).congr (fun _ ht => he l ht),?_⟩
  · intro t _
    simp [classicalTime]
  · intro l hl t ht
    rw [he _ ht]
    exact (hj.derivative l hl t ht).congr_of_mem (fun _ hs => he l hs) ht

include hab in
theorem classicalTime_represents (l j : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    Represents j (fun y => p.classicalTime l (t,y)) (p.jet l j t) := by
  refine ((p.family hab).represented (mem_univ (0 : Domain 0)) ht l j).symm.trans
    (Eventually.of_forall fun y => ?_)
  exact iteratedDerivWithin_congr
    (fun s hs => p.family_value hab (w := (s,y)) ⟨hs,mem_univ _⟩) ht

end Curvature.Parabolic.Continuation.Path
