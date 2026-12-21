import Curvature.Tensor.OneForm
import Curvature.Hilbert.CovariantProducts.Norm
import Curvature.Hilbert.CovariantProducts.Distribution

/-!
# Norm bound for every distribution of derivative slots

The individual terms retain the contraction constant one, independently
of which subset of the new slots is sent to the first factor.
-/

open Module
noncomputable section

namespace Curvature.Hilbert.CovariantProducts
open Commuted (Op)
open Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {r s t a b d : ℕ} (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u)
    (e : Basis (Fin 3) ℝ V) (he : ∀ i j, L (e i) (e j) = if i = j then 1 else 0)

include hs he in
theorem distribute_contractive {A : Op r s t} (h : Contractive L A)
    (a : ℕ) (w : Fin a → Bool) : Contractive L (distribute A a w).op := by
  induction a with
  | zero => exact h
  | succ a ih =>
    rw [distribute]
    by_cases hw : w 0 = true
    · rw [if_pos hw]
      exact Contractive.left L hs e he (ih (Fin.tail w))
    · rw [if_neg hw]
      exact Contractive.right L hs e he (ih (Fin.tail w))

include hs he in
theorem Cross.split_contractive (c : Cross r s t d a b) {m : ℕ} (J : Finset (Fin m)) :
    Contractive L (split c.op J).op :=
  distribute_contractive L hs e he (c.contractive L hs e he) m (subsets m J)

omit [FiniteDimensional ℝ V] in
include he in
theorem norm_sum {ι : Type*} (S : Finset ι) (F : ι → Tensor V 0 r) :
    metricNorm L (∑ i ∈ S, F i) ≤ ∑ i ∈ S, metricNorm L (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [metricNorm]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (metricNorm_properties he _ _ 1).2.1.trans (add_le_add le_rfl ih)

/-- Any permutations of the input slots and of all the remaining output
slots give admissible disjoint pairings of the indicated size. -/
def Cross.ofPermutations (hr : d ≤ r) (hs : d ≤ s)
    (u : Equiv.Perm (Fin r)) (v : Equiv.Perm (Fin s))
    (w : Equiv.Perm (Fin ((r-d)+(s-d)))) :
    Cross r s ((r-d)+(s-d)) d (r-d) (s-d) where
  first := u.trans ((finCongr (show r = d + (r-d) by omega)).trans finSumFinEquiv.symm)
  second := v.trans ((finCongr (show s = d + (s-d) by omega)).trans finSumFinEquiv.symm)
  order := finSumFinEquiv.trans w

def Cross.full (r : ℕ) : Cross r r 0 r 0 0 where
  first := (Equiv.sumEmpty (Fin r) (Fin 0)).symm
  second := (Equiv.sumEmpty (Fin r) (Fin 0)).symm
  order := Equiv.equivOfIsEmpty _ _

include hs he in
theorem full_pair (P Q : Tensor V 0 r) :
    scalarEquiv V ((Cross.full r).op.eval L P Q) = metricPair L 0 r P Q := by
  have hh := (Cross.full r).components_formula L hs e he P Q Fin.elim0
  rw [scalar_component] at hh
  rw [hh,metricPair_ortho he,Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  rfl

end Curvature.Hilbert.CovariantProducts
