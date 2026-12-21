import Curvature.DivCurl.Recovery.Current.Components
import Curvature.DivCurl.CurrentAlgebra
import Curvature.Tensor.WeightedContractions.Trace

/-!
# The two contraction patterns for the current

Step 3 of `st:a21-intrinsic-recovery:bounds`. In either term of the
current the derivative direction pairs with one distinguished input.
The other input stays free. All the output slots pair in order.
-/

open Module

noncomputable section

namespace Curvature.DivCurl.Recovery.Current

open Tensor Tensor.WeightedContractions

variable {n : ℕ}

/-- The first pair uses the derivative index. Setting `swap` switches
the free input and the input in this pair. -/
private def places (s : Fin (n+1)) (swap : Bool) :
    Fin (n+1+(n+2)) → Fin (pairedRank (n+1) 1) :=
  Fin.append
    (s.insertNth (α := fun _ => Fin (pairedRank (n+1) 1))
      (if swap then free (n+1) 0 else left 1 0) (fun l => left 1 l.succ))
    (Fin.cons (right 1 0)
      (s.insertNth (α := fun _ => Fin (pairedRank (n+1) 1))
        (if swap then left 1 0 else free (n+1) 0) (fun l => right 1 l.succ)))

private theorem places_surj (s : Fin (n+1)) (swap : Bool) :
    Function.Surjective (places s swap) := by
  intro i
  obtain ⟨j,rfl⟩ := (positions (n+1) 1).surjective i
  rcases j with j | j | j
  · change ∃ _, _ = left 1 j
    cases j using Fin.cases with
    | zero =>
      cases swap
      · exact ⟨Fin.castAdd (n+2) s, by simp [places]⟩
      · exact ⟨Fin.natAdd (n+1) s.succ, by simp [places]⟩
    | succ j => exact ⟨Fin.castAdd (n+2) (s.succAbove j), by simp [places]⟩
  · change ∃ _, _ = right 1 j
    cases j using Fin.cases with
    | zero => exact ⟨Fin.natAdd (n+1) 0, by simp [places]⟩
    | succ j => exact ⟨Fin.natAdd (n+1) (s.succAbove j).succ, by simp [places]⟩
  · change ∃ _, _ = free (n+1) j
    rw [Subsingleton.elim j 0]
    cases swap
    · exact ⟨Fin.natAdd (n+1) s.succ, by simp [places]⟩
    · exact ⟨Fin.castAdd (n+2) s, by simp [places]⟩

def order (s : Fin (n+1)) (swap : Bool) :
    Fin (pairedRank (n+1) 1) ≃ Fin (n+1+(n+2)) :=
  (Equiv.ofBijective (places s swap)
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨places_surj s swap, by simp only [Fintype.card_fin,pairedRank]; omega⟩)).symm

private theorem labels (s : Fin (n+1)) (swap : Bool) (i j : Spatial)
    (I : Fin n → Spatial) :
    let K : Fin (n+1) → Spatial := Fin.cons j I
    fill ![i] (n+1) (fun a => (K a, K a)) ∘ (order s swap).symm =
      Fin.append
        (s.insertNth (α := fun _ => Spatial) (if swap then i else j) I)
        (Fin.cons j (s.insertNth (α := fun _ => Spatial) (if swap then j else i) I)) := by
  dsimp only
  change _ ∘ places s swap = _
  funext a
  induction a using Fin.addCases with
  | left l =>
    induction l using s.succAboveCases
    · cases swap <;> simp [places, fill_left, fill_free]
    · simp [places, fill_left]
  | right l =>
    cases l using Fin.cases with
    | zero => simp [places, fill_right]
    | succ l =>
      induction l using s.succAboveCases
      · cases swap <;> simp [places, fill_left, fill_free]
      · simp [places, fill_right]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u)
    (e : Basis Spatial ℝ V) (he : ∀ i j, L (e i) (e j) = if i = j then 1 else 0)

include hs he in
theorem traces_ortho {m r : ℕ} (T : Tensor V 0 (pairedRank m r)) (J : Fin r → Spatial) :
    components e 0 r (traces L r m T) (Fin.elim0,J) =
      ∑ I : Fin m → Spatial,
        components e 0 _ T (Fin.elim0,fill J m (fun a => (I a,I a))) := by
  induction m with
  | zero =>
    rw [traces,Fintype.sum_subsingleton _ Fin.elim0,fill]
    rfl
  | succ m ih =>
    have hG : Matrix.of (fun i j => L (e i) (e j)) = 1 := by
      ext i j
      rw [Matrix.of_apply,he,Matrix.one_apply]
    rw [traces,ih,sum_tuples_succ,Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [tracePair_components L e hs,hG,inv_one]
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fill]
    simp only [Fin.cons_zero, Finset.mem_univ, if_true]
    rfl

theorem traces_add {m r : ℕ} (T U : Tensor V 0 (pairedRank m r)) :
    traces L r m (T + U) = traces L r m T + traces L r m U := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [traces,traces,traces,tracePair,map_add,map_add,ih]
    rfl

variable [FiniteDimensional ℝ V]

/-- Difference of the two reorderings before taking the paired traces. -/
def difference (s : Fin (n+1)) (T : Tensor V 0 (n+1+(n+2))) :
    Tensor V 0 (pairedRank (n+1) 1) :=
  permute (order s false) T - permute (order s true) T

/-- Vector tensor obtained from the two contractions of a product. -/
def combine (s : Fin (n+1)) (T : Tensor V 0 (n+1+(n+2))) : Tensor V 1 0 :=
  (lower L 0 0).symm (traces L 1 (n+1) (difference s T))

theorem combine_add (s : Fin (n+1)) (A B : Tensor V 0 (n+1+(n+2))) :
    combine L s (A+B) = combine L s A + combine L s B := by
  have hp (swap) : permute (order s swap) (A+B) =
      permute (order s swap) A + permute (order s swap) B := by
    apply (components (finBasis ℝ V) _ _).injective
    funext ij
    obtain ⟨I,J⟩ := ij
    rw [Subsingleton.elim I Fin.elim0]
    simp only [map_add,Pi.add_apply,permute_components]
  have hd : difference s (A+B) = difference s A + difference s B := by
    simp only [difference,hp]
    abel
  rw [combine,hd,traces_add,map_add]
  rfl

def entry (s : Fin (n+1)) (e : Basis Spatial ℝ V) (F : Tensor V 0 (n+1))
    (j : Spatial) (I : Fin n → Spatial) : ℝ :=
  components e 0 _ F (Fin.elim0,s.insertNth (α := fun _ => Spatial) j I)

include hs he in
theorem combine_components (s : Fin (n+1)) (F : Tensor V 0 (n+1)) (Z : Tensor V 0 (n+2))
    (i : Spatial) :
    components e 1 0 (combine L s (product F Z)) (![i],Fin.elim0) =
      ∑ j, ∑ I, (entry s e F j I * P s e Z j i I - entry s e F i I * P s e Z j j I) := by
  have h := raise_ortho L hs e he (0 : Fin 1) (0 : Fin 1)
    (traces L 1 (n+1) (difference s (product F Z))) Fin.elim0 Fin.elim0 i
  have hi : Fin.insertNth (α := fun _ : Fin 1 => Spatial) 0 i Fin.elim0 = ![i] := by
    funext a
    fin_cases a
    rfl
  rw [hi, traces_ortho L hs e he, sum_tuples_succ] at h
  refine h.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun I _ => ?_)
  rw [difference,map_sub,Pi.sub_apply,permute_components,permute_components,
    labels s false i j I,labels s true i j I]
  have hel : (Fin.elim0 : Fin (0+0) → Spatial) =
      Fin.append (Fin.elim0 : Fin 0 → Spatial) (Fin.elim0 : Fin 0 → Spatial) :=
    Subsingleton.elim _ _
  rw [hel,product_components e F Z,product_components e F Z]
  rfl

end Curvature.DivCurl.Recovery.Current
