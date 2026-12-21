import Curvature.Bel.VacuumCurrent.Derivative

/-!
# Trace of the current in a normal frame

For `st:fd021-1:vacuum-current`, trace in any adapted Lorentz frame.
The metric contraction on the derivative of the Bel tensor vanishes
by the signed Bianchi calculation.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.Region
open Current Chart VacuumDivergence

variable (R : Region) {p : ChartPoint} (e : Basis Slot ℝ ChartPoint)

theorem divergence_basis (J : ChartPoint → ChartPoint) (p : ChartPoint) :
    R.Divergence J p = ∑ i, e.repr (D R.O R.g J p (e i)) i := by
  let A := fderivWithin ℝ J R.O p +
    (R.g p).inverse.comp ((koszul (fderivWithin ℝ R.g R.O p)).flip (J p))
  have hs := traceL_eq_sum A basis
  rw [traceL_eq_sum A e] at hs
  simp only [Divergence,Basis.dualBasis_apply]
  exact hs.symm

theorem frame_coordinate (hf : Observer.LorentzFrame (R.g p).toBilinForm e 0)
    (X : ChartPoint) (i : Slot) : e.repr X i = WeylArray.sign i * R.g p X (e i) := by
  have he (j : Slot) : R.g p (e j) (e i) =
      if j = i then WeylArray.sign j else 0 := hf j i
  have ha : R.g p X (e i) = e.repr X i * WeylArray.sign i := by
    conv_lhs => rw [← e.sum_repr X]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,he,
      mul_ite,mul_zero,Fintype.sum_ite_eq']
  rw [ha,mul_left_comm,← sq,WeylArray.sign_sq,mul_one]

theorem source_zero {U : Set ChartPoint} {G : Current.Metric}
    (hG : IsMetricOn G U) (he : EqOn G R.g (R.O ∩ U)) (hp : p ∈ R.O) (hu : p ∈ U)
    (hf : Observer.LorentzFrame (G p).toBilinForm e 0) :
    ∑ i, WeylArray.sign i * currentSource e G p (e i) i = 0 := by
  have hs : PairSkew (curvatureArray e G p) :=
    ⟨fun _ _ _ _ => curvatureValue_swap_first _ _ _ _ _ _,
      fun _ _ _ _ => hG.curvatureValue_swap_last hu _ _ _ _⟩
  exact cancellation (R.derivative_bianchi hG he hp hu hf) hs 0 0 0

theorem current_trace (hp : p ∈ R.O) (hf : Observer.LorentzFrame (R.g p).toBilinForm e 0)
    (ht : e 0 = R.T p) :
    R.Divergence (R.current R.P) p =
      -3 * ∑ i, WeylArray.sign i *
        ∑ j : Spatial, entries e (R.bel p) i j.succ 0 0 *
          R.g p (D R.O R.g R.T p (e i)) (e j.succ) := by
  obtain ⟨U,G,hu,hG,he,_⟩ := R.metric p hp
  have hf' : Observer.LorentzFrame (G p).toBilinForm e 0 := by rw [he ⟨hp,hu⟩]; exact hf
  let P (i : Slot) := ∑ j : Spatial, entries e (R.bel p) i j.succ 0 0 *
    R.g p (D R.O R.g R.T p (e i)) (e j.succ)
  have heq (i : Slot) :
      e.repr (D R.O R.g (R.current R.P) p (e i)) i =
        -(WeylArray.sign i * currentSource e G p (e i) i) + -3 * (WeylArray.sign i * P i) := by
    have hh := R.current_derivative e hp hG hu he hf' ht (e i) i
    have hz : e.repr (D R.O R.g R.T p (e i)) 0 = 0 := by
      rw [R.frame_coordinate e hf,ht,(R.acceleration hp (e i) 0 rfl).1,mul_zero]
    rw [WeylArray.sum_slots,hz,mul_zero,zero_add] at hh
    have hj (j : Spatial) : e.repr (D R.O R.g R.T p (e i)) j.succ =
        R.g p (D R.O R.g R.T p (e i)) (e j.succ) := by
      rw [R.frame_coordinate e hf,WeylArray.sign_succ,one_mul]
    simp only [hj] at hh
    rw [R.frame_coordinate e hf,neg_eq_iff_eq_neg.mp hh]
    unfold P
    ring
  rw [R.divergence_basis e]
  simp only [heq,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    R.source_zero e hG he hp hu hf',neg_zero,zero_add,← Finset.mul_sum]
  rfl

end Curvature.Bel.Region
