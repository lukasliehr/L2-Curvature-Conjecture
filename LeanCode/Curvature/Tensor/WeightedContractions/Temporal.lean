import Curvature.Tensor.WeightedContractions.Slots

/-!
# Inserting a temporal vector into a tensor

For `st:fd189-1:contractions`, both the temporal positions and their
complement are enumerated in increasing order. The spatial inclusion
may be the differential of an embedding. No metric is required.
-/

open Module Set
noncomputable section

namespace Curvature.Tensor.WeightedContractions

variable {s : ℕ} (τ : Finset (Fin s))

theorem spatial_card : τᶜ.card = s - τ.card := by
  rw [Finset.card_compl,Fintype.card_fin]

def slotOrder : Fin τ.card ⊕ Fin (s - τ.card) ≃ Fin s :=
  finSumEquivOfFinset (s := τ) rfl (spatial_card τ)

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (T : E) (j : V →ₗ[ℝ] E)

/-- Arguments to a full ambient tensor in the original slot order. -/
def arguments (v : Fin (s - τ.card) → V) (i : Fin s) : E :=
  Sum.elim (fun _ => T) (j ∘ v) ((slotOrder τ).symm i)

theorem arguments_normal (v : Fin (s - τ.card) → V) {i : Fin s} (hi : i ∈ τ) :
    arguments τ T j v i = T := by
  have he : i ∈ range (τ.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨k,rfl⟩ := he
  rw [arguments,show τ.orderEmbOfFin rfl k = slotOrder τ (.inl k) from rfl,
    Equiv.symm_apply_apply]
  rfl

theorem arguments_spatial (v : Fin (s - τ.card) → V) (k : Fin (s - τ.card)) :
    arguments τ T j v (τᶜ.orderEmbOfFin (spatial_card τ) k) = j (v k) := by
  rw [arguments,show τᶜ.orderEmbOfFin (spatial_card τ) k = slotOrder τ (.inr k) from rfl,
    Equiv.symm_apply_apply]
  rfl

/-- Partial evaluation for an arbitrary real vector space. -/
def temporalForm (U : MultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    MultilinearMap ℝ (fun _ : Fin (s - τ.card) => V) ℝ :=
  (MultilinearMap.curryFinFinset ℝ ℝ E (s := τ) rfl (spatial_card τ)
    U (fun _ => T)).compLinearMap (fun _ => j)

theorem temporalForm_apply (U : MultilinearMap ℝ (fun _ : Fin s => E) ℝ)
    (v : Fin (s - τ.card) → V) :
    temporalForm τ T j U v = U (arguments τ T j v) := rfl

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]

def temporal (U : Tensor E 0 s) : Tensor V 0 (s - τ.card) :=
  (covariantEquiv V _).symm (temporalForm τ T j (covariantEquiv E s U))

theorem temporal_apply (U : Tensor E 0 s) (v : Fin (s - τ.card) → V) :
    covariantEquiv V _ (temporal τ T j U) v = covariantEquiv E _ U (arguments τ T j v) := by
  rw [temporal,LinearEquiv.apply_symm_apply]
  rfl

theorem temporal_components {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (U : Tensor E 0 s) (J : Fin (s - τ.card) → ι) :
    components b 0 _ (temporal τ T j U) (Fin.elim0,J) =
      covariantEquiv E _ U (arguments τ T j (b ∘ J)) := by
  rw [components_eq_evaluate,← covariant_apply,temporal_apply]

end Curvature.Tensor.WeightedContractions
