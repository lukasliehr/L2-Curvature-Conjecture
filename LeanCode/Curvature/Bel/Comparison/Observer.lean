import Curvature.Bel.CurvatureFlux
import Curvature.Bel.Comparison.Quantities

/-!
# Observer interpretation of the comparison terms

For `st:bel:comparison-cuts:balance`, the spacelike density counts
one eighth of the squared observer norm. Moving the null insertion
from the last slot to the first permutes the three remaining slots
and negates each entry. This reconciles the face convention with
the regional norms in Part 18.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Region
variable (R : Region) {p : ChartPoint}

theorem P_density_frame (hp : p ∈ R.O) (b : Basis Slot ℝ ChartPoint)
    (hb : Observer.LorentzFrame (R.g p).toBilinForm b 0) (ht : b 0 = R.T p)
    (ho : b.orientation = basis.orientation) :
    R.P p (R.T p) = 1/8 * WeylArray.lengthSq (entries b (R.curvature p)) := by
  have he : Observer.LorentzFrame (R.flat hp).toLinearMap b 0 := hb
  have hw := R.curvature_weyl hp
  have hx := (Q_components hw he ho).1
  rw [entries_leftDual he ho,(hw.entries he).dual_blocks.1,entries_apply,ht] at hx
  rw [R.P_apply,R.bel_eq hp,hx,(hw.entries he).length_sq]
  unfold Bel.energy
  ring

theorem P_density (hp : p ∈ R.O) :
    let F := Tensor.covariantEquiv _ 4 (R.curvature p)
    R.P p (R.T p) = 1/8 * Observer.contract
      (Observer.form (R.g p).toBilinForm (R.T p)) basis F F := by
  obtain ⟨b,hb,ht,ho⟩ := R.adapted hp
  have h : Observer.OrthoFrame (Observer.form (R.g p).toBilinForm (R.T p)) b := by
    rw [← ht]
    exact hb.ortho
  rw [R.P_density_frame hp b hb ht ho]
  dsimp only
  rw [h.contract_eq_sq]
  simp only [WeylArray.lengthSq, DivCurl.sum_tuples_succ, Fintype.sum_subsingleton _ Fin.elim0]
  refine congrArg ((1/8:ℝ) * ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => ?_)
  rw [entries_apply,value]
  exact congrArg (fun v => Tensor.covariantEquiv _ 4 (R.curvature p) v ^ 2)
    (by funext a; fin_cases a <;> rfl)

end Region

namespace Phase
variable {R : Region} (Q : Phase R) {p : ChartPoint}

theorem insert_first_frame (hp : p ∈ R.O) (b : Basis Slot ℝ ChartPoint)
    (hb : Observer.LorentzFrame (R.g p).toBilinForm b 0) (ht : b 0 = R.T p) :
    R.insertNormSq Q.L p = ∑ i : Slot, ∑ j : Slot, ∑ k : Slot,
      value (R.curvature p) (Q.L p) (b i) (b j) (b k) ^ 2 := by
  rw [Q.insert_norm_frame b hb ht]
  have hw := R.curvature_weyl hp
  have he (i j k : Slot) : Tensor.components b 0 3
      (insertLast (R.curvature p) (Q.L p)) (Fin.elim0,![i,j,k]) =
        -value (R.curvature p) (Q.L p) (b k) (b i) (b j) := by
    rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,
      show b ∘ ![i,j,k] = ![b i,b j,b k] by funext a; fin_cases a <;> rfl,
      insertLast_apply,hw.exchange,hw.first]
  simp only [he,neg_sq]
  rw [Finset.sum_comm (f := fun i k : Slot =>
    ∑ j, value (R.curvature p) (Q.L p) (b i) (b k) (b j) ^ 2)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Phase
end Curvature.Bel
