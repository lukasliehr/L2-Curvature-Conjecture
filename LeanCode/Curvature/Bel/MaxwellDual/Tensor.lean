import Curvature.Bel.MaxwellDual.Array
import Curvature.Bel.Frame
import Curvature.Bel.Conventions.Dual
import Curvature.Tensor.OneForm

/-!
# Maxwell contractions as tensors

Lemma 19.8 (`st:bel:maxwell-dual`). The single contraction, its trace
and the stress are intrinsic. Their component formulas allow any
ordered basis, including one unrelated to the observer frame.
-/

open Module
noncomputable section

namespace Curvature.Bel.Maxwell
open Tensor Tensor.WeightedContractions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def form (b : Basis Slot ℝ V) (F : Tensor V 0 2) : Form :=
  Matrix.of fun i j => components b 0 2 F (Fin.elim0,![i,j])

def alternating (F : Tensor V 0 2) : Prop :=
  ∀ x y, evaluate Fin.elim0 ![x,y] F = -evaluate Fin.elim0 ![y,x] F

def couple (L : V ≃ₗ[ℝ] Dual ℝ V) (F G : Tensor V 0 2) : Tensor V 0 2 :=
  contract 0 1 ((lower L (0 : Fin 1) (3 : Fin 4)).symm (product F G))

def pairing (L : V ≃ₗ[ℝ] Dual ℝ V) (F G : Tensor V 0 2) : ℝ :=
  scalarEquiv V (tracePair L (couple L F G))

variable {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {F G : Tensor V 0 2}

theorem form_apply (b : Basis Slot ℝ V) (F : Tensor V 0 2) (i j : Slot) :
    form b F i j = evaluate Fin.elim0 ![b i,b j] F := by
  rw [form,Matrix.of_apply,components_eq_evaluate,show b.dualBasis ∘ Fin.elim0 =
    (Fin.elim0 : Fin 0 → Dual ℝ V) from Subsingleton.elim _ _,
    show b ∘ ![i,j] = ![b i,b j] by funext a; fin_cases a <;> rfl]

theorem alternating.skew (h : alternating F) (b : Basis Slot ℝ V) : Skew (form b F) :=
  fun i j => by rw [form_apply,form_apply,h]

theorem form_ext (b : Basis Slot ℝ V) (h : ∀ i j, form b F i j = form b G i j) : F = G := by
  apply (components b 0 2).injective
  funext ⟨I,J⟩
  rw [show I = Fin.elim0 from Subsingleton.elim _ _,
    show J = ![J 0,J 1] by funext k; fin_cases k <;> rfl]
  exact h _ _

theorem form_couple (b : Basis Slot ℝ V) (hs : ∀ x y, L x y = L y x)
    (F G : Tensor V 0 2) (a c : Slot) :
    form b (couple L F G) a c =
      ∑ i, ∑ j, (Matrix.of fun p q => L (b p) (b q))⁻¹ i j * (form b F a i * form b G c j) := by
  rw [form,Matrix.of_apply,couple,contract_components]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [raise_components _ _ hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi : Fin.insertNth (α := fun _ => Slot) (3 : Fin 4) j
      (Fin.insertNth (α := fun _ => Slot) (1 : Fin 3) i ![a,c]) =
        Fin.append ![a,i] ![c,j] := by funext k; fin_cases k <;> rfl
  rw [hi]
  congr 1
  have he := product_components b F G Fin.elim0 Fin.elim0 ![a,i] ![c,j]
  rw [show Fin.append (Fin.elim0 : Fin 0 → Slot) (Fin.elim0 : Fin 0 → Slot) = Fin.elim0
    by funext k; exact Fin.elim0 k] at he
  exact he

theorem pairing_components (b : Basis Slot ℝ V) (hs : ∀ x y, L x y = L y x)
    (F G : Tensor V 0 2) :
    pairing L F G =
      ∑ i, ∑ j, (Matrix.of fun p q => L (b p) (b q))⁻¹ i j * form b (couple L F G) i j := by
  rw [pairing,← scalar_component b _ Fin.elim0 Fin.elim0,tracePair_components L b hs]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Fin.cons i (Fin.cons j (Fin.elim0 : Fin 0 → Slot)) = ![i,j] by
    funext a; fin_cases a <;> rfl]
  rfl

theorem couple_frame (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (F G : Tensor V 0 2) (a c : Slot) :
    form b (couple L F G) a c = row (form b F) (form b G) a c := by
  rw [form_couple b (symmetric hb)]
  simp [inverse_gram_eq hb,WeylArray.lorentz,Matrix.diagonal_apply,ite_mul,row]

theorem pairing_frame (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (F G : Tensor V 0 2) : pairing L F G = full (form b F) (form b G) := by
  rw [pairing_components b (symmetric hb)]
  simp [inverse_gram_eq hb,WeylArray.lorentz,Matrix.diagonal_apply,ite_mul,couple_frame hb,full]

variable [FiniteDimensional ℝ V]

theorem dual_frame (hb : Observer.LorentzFrame L.toLinearMap b 0)
    {o : Orientation ℝ V Slot} (ho : b.orientation = o) (F : Tensor V 0 2) :
    form b (leftDual L o F) = dual (form b F) := by
  ext i j
  have he (a c : Slot) : Fin.cons a (Fin.cons c (Fin.elim0 : Fin 0 → Slot)) = ![a,c] := by
    funext k; fin_cases k <;> rfl
  rw [form,Matrix.of_apply,← he i j,leftDual_frame hb]
  simp only [volume_entry hb ho,he,dual,form,Matrix.of_apply]

def tensor (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)
    (F G : Tensor V 0 2) : Tensor V 0 2 :=
  couple L F G + couple L (leftDual L o F) (leftDual L o G)

theorem form_tensor (b : Basis Slot ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (o : Orientation ℝ V Slot) (F G : Tensor V 0 2) (a c : Slot) :
    form b (tensor L o F G) a c =
      form b (couple L F G) a c + form b (couple L (leftDual L o F) (leftDual L o G)) a c := by
  simp [form,tensor]

end Curvature.Bel.Maxwell
