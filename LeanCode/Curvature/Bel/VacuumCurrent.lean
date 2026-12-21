import Curvature.Bel.VacuumCurrent.Trace
import Curvature.Bel.VacuumCurrent.Positivity

/-!
# Vacuum current on the comparison chart

Lemma 19.47 (`st:fd021-1:vacuum-current`). The negative metric
dual gives the positive acceleration term. The second form has
the negative convention on spatial vectors. Maximality removes
the spatial trace contribution exactly.
-/

open Module Set
noncomputable section

namespace Curvature.Bel.Region

variable (R : Region) {p : ChartPoint}

theorem vacuum_current (hp : p ∈ R.O) (e : Basis Slot ℝ ChartPoint)
    (hf : Observer.LorentzFrame (R.g p).toBilinForm e 0) (ht : e 0 = R.T p) :
    R.Divergence (R.current R.P) p =
      3 * (∑ i : Spatial, entries e (R.bel p) i.succ 0 0 0 *
        fderivWithin ℝ (Real.log ∘ R.n) R.O p (e i.succ)) +
      3 * ∑ i : Spatial, ∑ j : Spatial, entries e (R.bel p) i.succ j.succ 0 0 *
        R.k p (e i.succ) (e j.succ) := by
  have ha (j : Spatial) : R.g p (D R.O R.g R.T p (e 0)) (e j.succ) =
      fderivWithin ℝ (Real.log ∘ R.n) R.O p (e j.succ) := by
    have hz : (e j.succ).1 = 0 := by
      apply (R.spatial_iff hp _).mp
      rw [← ht]
      exact (hf 0 j.succ).trans (if_neg (Ne.symm (Fin.succ_ne_zero j)))
    rw [ht]
    exact (R.acceleration hp (R.T p) (e j.succ) hz).2
  have hs (j : Spatial) : entries e (R.bel p) 0 j.succ 0 0 =
      entries e (R.bel p) j.succ 0 0 0 := by
    rw [entries_apply,entries_apply,(R.bel_pairs hp).first]
  rw [R.current_trace e hp hf ht,WeylArray.sum_slots]
  simp only [WeylArray.sign_zero,WeylArray.sign_succ,ha,hs,neg_one_mul,one_mul,k,second,
    mul_neg,Finset.sum_neg_distrib]
  ring

theorem trace_term_zero (hp : p ∈ R.O) (e : Basis Slot ℝ ChartPoint)
    (hf : Observer.LorentzFrame (R.g p).toBilinForm e 0) (ht : e 0 = R.T p) (c : ℝ) :
    ∑ i : Spatial, ∑ j : Spatial,
      c * delta i j * R.k p (e i.succ) (e j.succ) = 0 := by
  have hm : ∑ i : Spatial, R.k p (e i.succ) (e i.succ) = 0 := R.maximal p hp e hf ht
  simp [delta,ite_mul,mul_ite,← Finset.mul_sum,hm]

end Curvature.Bel.Region
