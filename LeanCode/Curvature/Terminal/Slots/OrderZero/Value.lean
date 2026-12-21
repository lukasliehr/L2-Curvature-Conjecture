import Curvature.Tensor.WeightedContractions
import Curvature.DivCurl.Recovery.Current.Slots
import Curvature.DivCurl.Recovery.Restrict.Components

/-!
# Expressions in orthonormal spatial labels

For `st:fd189-1:curvature-slots` the same finite expression is used
for every manifold and frame. In an orthonormal basis the two labels
of each contraction coincide. Free labels stay in the indicated order.
-/

open Filter Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Terminal.Slots

open Tensor Tensor.WeightedContractions
open DivCurl.MaximalVacuum (slotEmbedding)
open DivCurl.Recovery.Current (traces_ortho)

abbrev Inputs := (a : Factor) → (Fin a.rank → Spatial) → ℝ

def factors (A : Inputs) : (l : List Factor) → (Fin (arity l) → Spatial) → ℝ
  | [], _ => 1
  | f :: l, J => A f (J ∘ Fin.castAdd (arity l)) * factors A l (J ∘ Fin.natAdd f.rank)

variable {s w : ℕ}

def evaluate (A : Inputs) (t : Term s w) (J : Fin s → Spatial) :=
  t.coefficient * ∑ P : Fin t.pairs → Spatial, factors A t.factors (t.labels (fun a => (P a,P a)) J)

def value (A : Inputs) (e : Expression s w) (J : Fin s → Spatial) :=
  (e.map (fun t => evaluate A t J)).sum

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis Spatial ℝ V) (A : Assignment V)

def coordinates : Inputs := fun a J => components b 0 _ (A a) (Fin.elim0,J)

theorem factors_eq (l : List Factor) (J : Fin (arity l) → Spatial) :
    factors (coordinates b A) l J = (factorEntries A b l J).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [factors,factorEntries,List.prod_cons,ih,coordinates]

variable [FiniteDimensional ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ x y, L x y = L y x)
    (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)

include hs hb

theorem evaluate_eq (t : Term s w) (J : Fin s → Spatial) :
    components b 0 _ (t.realize A L) (Fin.elim0,J) = evaluate (coordinates b A) t J := by
  rw [Term.realize,map_smul,Pi.smul_apply,smul_eq_mul,traces_ortho L hs b hb,evaluate]
  refine congrArg (t.coefficient * ·) (Finset.sum_congr rfl fun P _ => ?_)
  rw [permute_components,tensorProduct_components,factors_eq]
  rfl

theorem value_eq (e : Expression s w) (J : Fin s → Spatial) :
    components b 0 _ (e.realize A L) (Fin.elim0,J) = value (coordinates b A) e J := by
  rw [Expression.realize_components,value]
  simp only [evaluate_eq b A L hs hb]

end Curvature.Terminal.Slots
