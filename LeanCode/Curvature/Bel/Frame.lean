import Curvature.Bel.Conventions.Fibre
import Curvature.Bel.Frame.Alternating

/-!
# Components and contractions of the volume

Lemma 19.4 (`st:bel:frame`). The signs refer to the spacetime
orientation and count the time index from zero. See also
`WeylArray.epsilon_contract` and `WeylArray.epsilon_contract_two`.
-/

open Module
noncomputable section

namespace Curvature.Bel

open WeylArray

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {o : Orientation ℝ V Slot}

theorem volume_permutation (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) (σ : Equiv.Perm Slot) :
    volume L o (b ∘ σ) = Equiv.Perm.sign σ • (1 : ℝ) := by
  rw [volume_frame hb ho,AlternatingMap.map_perm,Basis.det_self]

theorem volume_repeat (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)
    (b : Basis Slot ℝ V) (v : Slot → Slot) (h : ¬Function.Injective v) :
    volume L o (b ∘ v) = 0 :=
  (volume L o).map_eq_zero_of_not_injective _ fun he => h (Function.Injective.of_comp he)

private theorem det_table (b : Basis Slot ℝ V) (a c d e : Slot) :
    b.det ![b a,b c,b d,b e] = epsilon4 a c d e := by
  let F : Components := fun i j k l => b.det ![b i,b j,b k,b l]
  have h : PairSkew F := by
    constructor
    · intro i j k l
      have he : ![b j,b i,b k,b l] ∘ Equiv.swap (0 : Slot) 1 = ![b i,b j,b k,b l] := by
        funext m; fin_cases m <;> rfl
      exact (congrArg b.det he.symm).trans (b.det.map_swap _ (by decide : (0 : Slot) ≠ 1))
    · intro i j k l
      have he : ![b i,b j,b l,b k] ∘ Equiv.swap (2 : Slot) 3 = ![b i,b j,b k,b l] := by
        funext m; fin_cases m <;> rfl
      exact (congrArg b.det he.symm).trans (b.det.map_swap _ (by decide : (2 : Slot) ≠ 3))
  have hm (i j k l : Slot) : F i j k l = -F i k j l := by
    have he : ![b i,b k,b j,b l] ∘ Equiv.swap (1 : Slot) 2 = ![b i,b j,b k,b l] := by
      funext m; fin_cases m <;> rfl
    exact (congrArg b.det he.symm).trans (b.det.map_swap _ (by decide : (1 : Slot) ≠ 2))
  have h₀ : F 0 1 2 3 = 1 := by
    have he : ![b 0,b 1,b 2,b 3] = ⇑b := by funext m; fin_cases m <;> rfl
    exact (congrArg b.det he).trans b.det_self
  exact (alternating_entries h hm a c d e).trans (by rw [h₀,one_mul])

theorem volume_entry (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (ho : b.orientation = o) (a c d e : Slot) :
    volume L o ![b a,b c,b d,b e] = epsilon4 a c d e := by
  rw [volume_frame hb ho,det_table]

theorem entries_volumeTensor [FiniteDimensional ℝ V]
    (hb : Observer.LorentzFrame L.toLinearMap b 0) (ho : b.orientation = o) :
    entries b (volumeTensor L o) = epsilon4 := by
  funext a c d e
  rw [entries_apply,volumeTensor_apply,volume_entry hb ho]

end Curvature.Bel
