import Curvature.Terminal.InitialProducts
import Curvature.DivCurl.Recovery.Commute.Jets
import Curvature.DivCurl.Recovery.Restrict.Components

/-!
# An absolute majorant for weighted contractions

For Proposition 126.13 (`st:a2-initial-jets:bound`), use the same
positive sum of products at every point. It is continuous even though
the orthonormal basis used to prove the estimate can vary arbitrarily.
The number of paired-index assignments depends only on the expression.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Terminal.InitialJets

open Harmonic (X)
open Tensor Tensor.WeightedContractions
open DivCurl (Frame)
open DivCurl.Recovery.Commute (abs_entry_le)
open InitialProducts (magnitude magnitude_nonneg prod prod_nonneg continuous_prod)

variable (D : MaximalData) {x : D.M} (e : Frame D.metric x) {s w : ℕ}

theorem gram_le (i j : Spatial) : |Initial.inverseGram D.metric e.val i j| ≤ 1 := by
  have he : Matrix.of (fun i j => D.metric.flat x (e.val i) (e.val j)) = 1 := by
    ext i j
    rw [Matrix.of_apply,Matrix.one_apply]
    exact e.property _ _
  rw [Initial.inverseGram,he,inv_one,Matrix.one_apply]
  split <;> norm_num

theorem entry_le (a : Factor) (J : Fin a.rank → Spatial) :
    |components e.val 0 _ (a.value D.metric D.k_regular.coarea x) (Fin.elim0,J)| ≤
      magnitude D a x := by
  by_cases ha : a = .g
  · subst a
    letI := tangent_finite 𝓘(ℝ,X) x
    change Fin 2 → Spatial at J
    rw [magnitude,if_pos rfl,Factor.value]
    change |components e.val 0 2 (ofFormField D.g x) (Fin.elim0,J)| ≤ 1
    rw [components_eq_evaluate,ofFormField,ofBilinear_apply]
    change |(D.g x).toBilinForm (e.val (J 0)) (e.val (J 1))| ≤ 1
    rw [e.property]
    split <;> norm_num
  rw [magnitude,if_neg ha]
  exact abs_entry_le D.metric _ _ J e

theorem factorEntries_le (l : List Factor) (J : Fin (arity l) → Spatial) :
    |(factorEntries (atPoint D.metric D.k_regular.coarea x) e.val l J).prod| ≤ prod D l x := by
  induction l with
  | nil => simp [factorEntries,InitialProducts.prod]
  | cons a l ih =>
    rw [factorEntries,List.prod_cons,abs_mul]
    exact mul_le_mul (entry_le D e a _) (ih _) (abs_nonneg _) (magnitude_nonneg D a x)

def factorCost (t : Term s w) :=
  |t.coefficient| * (Fintype.card (Fin t.pairs → Spatial × Spatial) : ℝ)

def cost (E : Expression s w) := (E.map factorCost).sum

def majorant (E : Expression s w) (x : D.M) :=
  (E.map fun t => factorCost t * prod D t.factors x).sum

theorem factorCost_nonneg (t : Term s w) : 0 ≤ factorCost t := by unfold factorCost; positivity

theorem cost_nonneg (E : Expression s w) : 0 ≤ cost E := by
  induction E with
  | nil => exact le_rfl
  | cons t E ih => exact add_nonneg (factorCost_nonneg t) ih

theorem majorant_nonneg (E : Expression s w) (x : D.M) : 0 ≤ majorant D E x := by
  induction E with
  | nil => exact le_rfl
  | cons t E ih => exact add_nonneg (mul_nonneg (factorCost_nonneg t) (prod_nonneg D _ x)) ih

theorem continuous_majorant (E : Expression s w) : Continuous (majorant D E) := by
  induction E with
  | nil => exact continuous_const
  | cons t E ih => exact (continuous_const.mul (continuous_prod D t.factors)).add ih

theorem term_le (t : Term s w) (J : Fin s → Spatial) :
    |components e.val 0 _ (t.value D.metric D.k_regular.coarea x) (Fin.elim0,J)| ≤
      factorCost t * prod D t.factors x := by
  rw [t.value_components D.metric D.k_regular.coarea e.val,abs_mul,factorCost,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
  let c := prod D t.factors x
  have hn := prod_nonneg D t.factors x
  refine le_trans (b := ∑ _ : Fin t.pairs → Spatial × Spatial, c) ?_
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])
  refine Finset.sum_le_sum fun P _ => ?_
  rw [abs_mul,Finset.abs_prod]
  have hi : (∏ i, |Initial.inverseGram D.metric e.val (P i).1 (P i).2|) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => gram_le D e _ _)
  exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans (factorEntries_le D e _ _)

theorem expression_le (E : Expression s w) (J : Fin s → Spatial) :
    |components e.val 0 _ (E.value D.metric D.k_regular.coarea x) (Fin.elim0,J)| ≤
      majorant D E x := by
  induction E with
  | nil => simp [majorant]
  | cons t E ih =>
    rw [Expression.value_cons,Pi.add_apply, map_add,Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (term_le D e t J) ih)

end Curvature.Terminal.InitialJets
