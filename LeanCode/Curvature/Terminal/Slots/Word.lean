import Curvature.Terminal.Slots.Word.Normal

/-!
# The universal spatial expression of an ambient jet component

For `init:slots` the recursion on words produces a finite contraction
list with exactly the requested rank and weight. Both the state space
and the construction here are independent of all manifold universes.
-/

open Module
noncomputable section

namespace Curvature.Terminal.Slots
open Tensor.WeightedContractions
open DivCurl.MaximalVacuum (slotEmbedding)

def slots (q : ℕ) (τ : Finset (Fin (4+q))) : Expression (4+q-τ.card) (q+2) :=
  (order_expr (all_orders q) τ).choose

theorem slots_read (q : ℕ) (τ : Finset (Fin (4+q))) (p : Sample)
    (J : Fin (4+q-τ.card) → Spatial) :
    value (inputs p) (slots q τ) J = p.val.jet (List.ofFn (slotEmbedding τ J)) :=
  (order_expr (all_orders q) τ).choose_spec p J

end Curvature.Terminal.Slots
