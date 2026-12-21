import Curvature.Bel.Conventions.Fibre

/-!
# Left dual of a tensor-valued two-form

Definition 19.1 (`st:bel:conventions`), (C5). Raise the last two indices
of the volume and pair them against the first two lower indices of
the input. The ordered auxiliary list can be empty.
-/

open Module
noncomputable section

namespace Curvature.Bel

open Tensor Tensor.WeightedContractions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {n : ℕ}

def raiseLastPair (L : V ≃ₗ[ℝ] Dual ℝ V) (F : Tensor V 0 4) : Tensor V 2 2 :=
  (lower L (0 : Fin 2) (2 : Fin 3)).symm
    ((lower L (0 : Fin 1) (3 : Fin 4)).symm F)

theorem raiseLastPair_components (b : Basis Slot ℝ V) (hs : ∀ x y, L x y = L y x)
    (F : Tensor V 0 4) (a c i j : Slot) :
    let G := (Matrix.of fun p q => L (b p) (b q))⁻¹
    components b 2 2 (raiseLastPair L F) (![i,j],![a,c]) =
      ∑ p, G i p * ∑ q, G j q * entries b F a c p q := by
  dsimp only
  have he (i j : Slot) :
      Fin.insertNth (α := fun _ => Slot) (0 : Fin 2) i ![j] = ![i,j] := by
    funext k; fin_cases k <;> rfl
  have hf (j : Slot) :
      Fin.insertNth (α := fun _ => Slot) (0 : Fin 1) j Fin.elim0 = ![j] := by
    funext k; fin_cases k; rfl
  have ha (p : Slot) :
      Fin.insertNth (α := fun _ => Slot) (2 : Fin 3) p ![a,c] = ![a,c,p] := by
    funext k; fin_cases k <;> rfl
  have hc (p q : Slot) :
      Fin.insertNth (α := fun _ => Slot) (3 : Fin 4) q ![a,c,p] = ![a,c,p,q] := by
    funext k; fin_cases k <;> rfl
  rw [raiseLastPair, ← he i j, raise_components b L hs]
  simp only [ha, ← hf j, raise_components b L hs, hc, entries]

theorem raiseLastPair_frame (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (F : Tensor V 0 4) (a c i j : Slot) :
    components b 2 2 (raiseLastPair L F) (![i,j],![a,c]) =
      WeylArray.sign i * WeylArray.sign j * entries b F a c i j := by
  rw [raiseLastPair_components b (symmetric hb)]
  simp [inverse_gram_eq hb,WeylArray.lorentz,Matrix.diagonal_apply,ite_mul,mul_assoc]

/-- Rotate the two uncontracted indices of the second factor back to the front. -/
private def restore (n : ℕ) : Equiv.Perm (Fin (n+2)) :=
  (finAddFlip.trans (finCongr (Nat.add_comm 2 n))).symm

private theorem restore_tuple (a c : Slot) (I : Fin n → Slot) :
    (Fin.cons a (Fin.cons c I)) ∘ (restore n).symm = Fin.append I ![a,c] := by
  refine funext (Fin.addCases (fun k => ?_) fun k => ?_)
  · simp only [restore,Equiv.symm_symm,Function.comp_apply,Equiv.trans_apply,
      finAddFlip_apply_castAdd,Fin.append_left]
    rw [show finCongr (Nat.add_comm 2 n) (Fin.natAdd 2 k) = k.succ.succ by
      ext; simp, Fin.cons_succ, Fin.cons_succ]
  · simp only [restore,Equiv.symm_symm,Function.comp_apply,Equiv.trans_apply,
      finAddFlip_apply_natAdd,Fin.append_right]
    fin_cases k <;> rfl

variable [FiniteDimensional ℝ V]

/-- Act by a mixed (2,2)-tensor on the leading two covariant slots. -/
def applyPair (A : Tensor V 2 2) (F : Tensor V 0 (n+2)) : Tensor V 0 (n+2) :=
  permute (restore n) (contract 0 0 (contract 0 0 (product (r := 0) (s := n+2) (r' := 2) (s' := 2) F A)))

theorem applyPair_components (b : Basis Slot ℝ V) (A : Tensor V 2 2)
    (F : Tensor V 0 (n+2)) (a c : Slot) (I : Fin n → Slot) :
    components b 0 _ (applyPair A F) (Fin.elim0,Fin.cons a (Fin.cons c I)) =
      ∑ i, ∑ j, components b 2 2 A (![i,j],![a,c]) *
        components b 0 _ F (Fin.elim0, Fin.cons i (Fin.cons j I)) := by
  rw [applyPair,permute_components,restore_tuple]
  simp only [contract_components, Fin.insertNth_zero']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi : Fin.append (Fin.elim0 : Fin 0 → Slot) ![i,j] =
      Fin.cons i (Fin.cons j (Fin.elim0 : Fin 0 → Slot)) := by
    funext k; fin_cases k <;> rfl
  have hj : Fin.append (Fin.cons i (Fin.cons j I)) ![a,c] =
      Fin.cons i (Fin.cons j (Fin.append I ![a,c])) := by
    rw [Fin.append_cons,Fin.append_cons]
    rfl
  rw [← hi, ← hj]
  exact (product_components b F A Fin.elim0 ![i,j] (Fin.cons i (Fin.cons j I))
    ![a,c]).trans (mul_comm _ _)

def leftDual (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)
    (F : Tensor V 0 (n+2)) : Tensor V 0 (n+2) :=
  (1/2 : ℝ) • applyPair (raiseLastPair L (volumeTensor L o)) F

theorem leftDual_components (b : Basis Slot ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (o : Orientation ℝ V Slot) (F : Tensor V 0 (n+2)) (a c : Slot) (I : Fin n → Slot) :
    components b 0 _ (leftDual L o F) (Fin.elim0,Fin.cons a (Fin.cons c I)) =
      (1/2 : ℝ) * ∑ i, ∑ j, components b 2 2 (raiseLastPair L (volumeTensor L o))
        (![i,j],![a,c]) * components b 0 _ F (Fin.elim0, Fin.cons i (Fin.cons j I)) := by
  rw [leftDual,map_smul,Pi.smul_apply,smul_eq_mul,applyPair_components]

theorem leftDual_frame (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) (F : Tensor V 0 (n+2)) (a c : Slot) (I : Fin n → Slot) :
    components b 0 _ (leftDual L o F) (Fin.elim0,Fin.cons a (Fin.cons c I)) =
      (1/2 : ℝ) * ∑ i, ∑ j, WeylArray.sign i * WeylArray.sign j *
        volume L o ![b a,b c,b i,b j] *
        components b 0 _ F (Fin.elim0, Fin.cons i (Fin.cons j I)) := by
  rw [leftDual_components]
  simp only [raiseLastPair_frame hb,entries_apply,volumeTensor_apply]

end Curvature.Bel
