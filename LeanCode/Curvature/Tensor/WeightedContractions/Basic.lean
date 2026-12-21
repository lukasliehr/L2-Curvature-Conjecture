import Curvature.Tensor.OneForm
import Curvature.Tensor.WeightedContractions.Trace

/-!
# Syntax and fibrewise meaning of weighted contractions

Factor lists are ordered and may contain repetitions. A bijection
from the paired and free slots to the concatenated factor slots
encodes precisely a disjoint list of pairs and an ordering of its
complement. The rank and weight are fixed across a whole expression.

See `st:fd189-1:contractions`.
-/

open Module
noncomputable section

namespace Curvature.Tensor.WeightedContractions

inductive Factor
  | g
  | k
  | R (a : ℕ)
  | J (a : ℕ)
  deriving DecidableEq

def Factor.rank : Factor → ℕ
  | .g | .k => 2
  | .R a => 2+a
  | .J a => 2+(a+1)

def Factor.weight : Factor → ℕ
  | .g => 0
  | .k => 1
  | .R a | .J a => a+2

abbrev arity (l : List Factor) : ℕ := (l.map Factor.rank).sum

structure Term (s w : ℕ) where
  coefficient : ℝ
  factors : List Factor
  weight_eq : (factors.map Factor.weight).sum = w
  pairs : ℕ
  layout : Fin (pairedRank pairs s) ≃ Fin (arity factors)

abbrev Expression (s w : ℕ) := List (Term s w)

variable {s w : ℕ} {ι : Type*}

namespace Term

variable (t : Term s w)

def slots : (Fin t.pairs ⊕ Fin t.pairs ⊕ Fin s) ≃ Fin (arity t.factors) :=
  (positions t.pairs s).trans t.layout

def labels (P : Fin t.pairs → ι × ι) (J : Fin s → ι) : Fin (arity t.factors) → ι :=
  fill J t.pairs P ∘ t.layout.symm

theorem labels_left (P : Fin t.pairs → ι × ι) (J : Fin s → ι) (j : Fin t.pairs) :
    t.labels P J (t.slots (.inl j)) = (P j).1 := by
  change fill J _ P (t.layout.symm (t.layout (left s j))) = _
  rw [Equiv.symm_apply_apply,fill_left]

theorem labels_right (P : Fin t.pairs → ι × ι) (J : Fin s → ι) (j : Fin t.pairs) :
    t.labels P J (t.slots (.inr (.inl j))) = (P j).2 := by
  change fill J _ P (t.layout.symm (t.layout (right s j))) = _
  rw [Equiv.symm_apply_apply,fill_right]

theorem labels_free (P : Fin t.pairs → ι × ι) (J : Fin s → ι) (j : Fin s) :
    t.labels P J (t.slots (.inr (.inr j))) = J j := by
  change fill J _ P (t.layout.symm (t.layout (free t.pairs j))) = _
  rw [Equiv.symm_apply_apply,fill_free]

end Term

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Fibre interpretation of the factor alphabet. -/
abbrev Assignment (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  (a : Factor) → Tensor V 0 a.rank

variable (A : Assignment V)

/-- The tensor product in list order. Its empty case is the scalar one. -/
def tensorProduct : (l : List Factor) → Tensor V 0 (arity l)
  | [] => (scalarEquiv V).symm 1
  | a::l => product (A a) (tensorProduct l)

variable [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)

/-- Each head takes the first block of indices and leaves the rest
for the tail of the factor list. -/
def factorEntries : (l : List Factor) → (Fin (arity l) → ι) → List ℝ
  | [], _ => []
  | a::l, J =>
    components b 0 _ (A a) (Fin.elim0,J ∘ Fin.castAdd (arity l)) ::
      factorEntries l (J ∘ Fin.natAdd a.rank)

theorem tensorProduct_components (l : List Factor) (J : Fin (arity l) → ι) :
    components b 0 _ (tensorProduct A l) (Fin.elim0,J) = (factorEntries A b l J).prod := by
  induction l with
  | nil =>
    rw [tensorProduct,factorEntries,List.prod_nil]
    exact (scalar_component b _ Fin.elim0 J).trans ((scalarEquiv V).apply_symm_apply _)
  | cons a l ih =>
    rw [tensorProduct,factorEntries,List.prod_cons,← ih]
    have he := product_components b (A a) (tensorProduct A l) Fin.elim0 Fin.elim0
      (J ∘ Fin.castAdd (arity l)) (J ∘ Fin.natAdd a.rank)
    have h₀ : Fin.append (Fin.elim0 : Fin 0 → ι) Fin.elim0 = (Fin.elim0 : Fin 0 → ι) :=
      funext fun i => Fin.elim0 i
    have h₁ : Fin.append (J ∘ Fin.castAdd (arity l)) (J ∘ Fin.natAdd a.rank) = J :=
      Fin.append_castAdd_natAdd
    erw [h₀,h₁] at he
    exact he

variable [FiniteDimensional ℝ V] (L : V ≃ₗ[ℝ] Dual ℝ V)

def Term.realize (t : Term s w) : Tensor V 0 s :=
  t.coefficient • traces L s t.pairs (permute t.layout (tensorProduct A t.factors))

def Expression.realize (e : Expression s w) : Tensor V 0 s :=
  (e.map (Term.realize A L)).sum

theorem Term.realize_components (hL : ∀ u v, L u v = L v u) (t : Term s w) (J : Fin s → ι) :
    components b 0 s (t.realize A L) (Fin.elim0,J) =
      t.coefficient * ∑ P : Fin t.pairs → ι × ι,
        (∏ i, (Matrix.of fun a c => L (b a) (b c))⁻¹ (P i).1 (P i).2) *
          (factorEntries A b t.factors (t.labels P J)).prod := by
  rw [realize,map_smul,Pi.smul_apply,smul_eq_mul,traces_components L b hL]
  refine congrArg (t.coefficient * ·) (Finset.sum_congr rfl fun P _ => ?_)
  rw [permute_components,tensorProduct_components]
  rfl

theorem Expression.realize_components (e : Expression s w) (J : Fin s → ι) :
    components b 0 s (e.realize A L) (Fin.elim0,J) =
      (e.map (fun t => components b 0 s (t.realize A L) (Fin.elim0,J))).sum := by
  induction e with
  | nil => simp [realize]
  | cons t l ih =>
    simp only [realize,List.map_cons,List.sum_cons,map_add,Pi.add_apply] at *
    rw [ih]

end Curvature.Tensor.WeightedContractions
