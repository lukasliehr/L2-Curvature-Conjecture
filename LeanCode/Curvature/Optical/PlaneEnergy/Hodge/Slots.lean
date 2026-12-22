import Curvature.DivCurl.Recovery.Current.Field

/-!
# The two contractions of the current in any dimension

For `st:fd109-2:face-hodge`. The current of a covariant tensor pairs its
first slot with the derivative slot and keeps one free input. The slot
orders of the spatial recovery current are used, with components in an
orthonormal basis of arbitrary finite index type.
-/

open Module
noncomputable section

namespace Curvature.Optical.PlaneHodge

open Tensor Tensor.WeightedContractions
open DivCurl (sum_tuples_succ)
open DivCurl.Recovery.Current (order difference combine)

variable {κ : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

private def places (swap : Bool) : Fin (n+1+(n+2)) → Fin (pairedRank (n+1) 1) :=
  Fin.append
    ((0 : Fin (n+1)).insertNth (α := fun _ => Fin (pairedRank (n+1) 1))
      (if swap then free (n+1) 0 else left 1 0) (fun l => left 1 l.succ))
    (Fin.cons (right 1 0)
      ((0 : Fin (n+1)).insertNth (α := fun _ => Fin (pairedRank (n+1) 1))
        (if swap then left 1 0 else free (n+1) 0) (fun l => right 1 l.succ)))

private theorem order_places (swap : Bool) :
    ⇑(order (0 : Fin (n+1)) swap).symm = places swap := rfl

private theorem labels (swap : Bool) (i j : κ) (I : Fin n → κ) :
    let K : Fin (n+1) → κ := Fin.cons j I
    fill ![i] (n+1) (fun a => (K a,K a)) ∘ (order (0 : Fin (n+1)) swap).symm =
      Fin.append (Fin.cons (if swap then i else j) I)
        (Fin.cons j (Fin.cons (if swap then j else i) I)) := by
  dsimp only
  rw [order_places]
  funext a
  induction a using Fin.addCases with
  | left l =>
    cases l using Fin.cases with
    | zero => cases swap <;> simp [places,Fin.insertNth_zero',fill_left,fill_free]
    | succ l => simp [places,Fin.insertNth_zero',fill_left]
  | right l =>
    cases l using Fin.cases with
    | zero => simp [places,fill_right]
    | succ l =>
      cases l using Fin.cases with
      | zero => cases swap <;> simp [places,Fin.insertNth_zero',fill_left,fill_free]
      | succ l => simp [places,Fin.insertNth_zero',fill_right]

variable [Fintype κ] [DecidableEq κ]

/-- Components with the first slot separated. -/
def entry (e : Basis κ ℝ V) (F : Tensor V 0 (n+1)) (j : κ) (I : Fin n → κ) : ℝ :=
  components e 0 _ F (Fin.elim0,Fin.cons j I)

/-- Components with the first two slots separated. -/
def jet (e : Basis κ ℝ V) (Z : Tensor V 0 (n+2)) (i j : κ) (I : Fin n → κ) : ℝ :=
  components e 0 _ Z (Fin.elim0,Fin.cons i (Fin.cons j I))

variable (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u)
    (e : Basis κ ℝ V) (he : ∀ i j, L (e i) (e j) = if i = j then 1 else 0)

include hs he

theorem traces_ortho {m r : ℕ} (T : Tensor V 0 (pairedRank m r)) (J : Fin r → κ) :
    components e 0 r (traces L r m T) (Fin.elim0,J) =
      ∑ I : Fin m → κ, components e 0 _ T (Fin.elim0,fill J m (fun a => (I a,I a))) := by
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
    simp only [Fin.cons_zero,Finset.mem_univ,if_true]
    rfl

theorem raise_ortho (T : Tensor V 0 1) (i : κ) :
    components e 1 0 ((lower L 0 0).symm T) (![i],Fin.elim0) =
      components e 0 1 T (Fin.elim0,![i]) := by
  have hG : (Matrix.of fun a c => L (e a) (e c)) = 1 := by
    ext a c
    rw [Matrix.of_apply,he,Matrix.one_apply]
  have hi : (![i] : Fin 1 → κ) = Fin.insertNth (α := fun _ => κ) 0 i Fin.elim0 := by
    funext a
    fin_cases a
    rfl
  rw [hi,raise_components e L hs,hG,inv_one]
  simp [Matrix.one_apply]

variable [FiniteDimensional ℝ V]

/-- The free input meets the derivative of the first slot, minus the trace term. -/
theorem combine_components (F : Tensor V 0 (n+1)) (Z : Tensor V 0 (n+2)) (i : κ) :
    components e 1 0 (combine L 0 (product F Z)) (![i],Fin.elim0) =
      ∑ j, ∑ I, (entry e F j I * jet e Z j i I - entry e F i I * jet e Z j j I) := by
  rw [combine]
  refine (raise_ortho L hs e he (traces L 1 (n+1) (difference 0 (product F Z))) i).trans ?_
  rw [traces_ortho L hs e he,sum_tuples_succ]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun I _ => ?_
  rw [difference,map_sub,Pi.sub_apply,permute_components,permute_components,
    labels false i j I,labels true i j I]
  have hel : (Fin.elim0 : Fin (0+0) → κ) =
      Fin.append (Fin.elim0 : Fin 0 → κ) (Fin.elim0 : Fin 0 → κ) := Subsingleton.elim _ _
  rw [hel,product_components e F Z,product_components e F Z]
  rfl

omit [FiniteDimensional ℝ V] hs in
theorem norm_sq {r : ℕ} (F : Tensor V 0 r) :
    metricNorm L F ^ 2 = ∑ J : Fin r → κ, components e 0 r F (Fin.elim0,J) ^ 2 := by
  rw [metricNorm_ortho he,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ Fin.elim0]

omit [FiniteDimensional ℝ V] hs in
theorem entry_sq (F : Tensor V 0 (n+1)) :
    metricNorm L F ^ 2 = ∑ i, ∑ I, entry e F i I ^ 2 := by
  rw [norm_sq L e he,sum_tuples_succ]
  rfl

omit [FiniteDimensional ℝ V] hs in
theorem jet_sq (Z : Tensor V 0 (n+2)) :
    metricNorm L Z ^ 2 = ∑ i, ∑ j, ∑ I, jet e Z i j I ^ 2 := by
  rw [entry_sq L e he Z]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_tuples_succ]
  rfl

omit [FiniteDimensional ℝ V] hs in
theorem component_le {r : ℕ} (F : Tensor V 0 r) (J : Fin r → κ) :
    |components e 0 r F (Fin.elim0,J)| ≤ metricNorm L F := by
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [norm_sq L e he]
  exact Finset.single_le_sum (f := fun q => components e 0 r F (Fin.elim0,q) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ J)

omit [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ V] hs he in
/-- The first products of the divergence are three squares. -/
theorem principal [Fintype κ] {A : Type*} [Fintype A] (z : κ → κ → A → ℝ) :
    (∑ i, ∑ j, ∑ a, (z i j a * z j i a - z i i a * z j j a)) =
      (∑ i, ∑ j, ∑ a, z i j a ^ 2) -
      (1/2) * (∑ i, ∑ j, ∑ a, (z i j a - z j i a)^2) -
      ∑ a, (∑ i, z i i a)^2 := by
  have ht : (∑ i, ∑ j, ∑ a, z i i a * z j j a) = ∑ a, (∑ i, z i i a)^2 := by
    simp only [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun a i => ∑ j, z i i a * z j j a)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hc : (∑ i, ∑ j, ∑ a, z j i a ^ 2) = ∑ i, ∑ j, ∑ a, z i j a ^ 2 :=
    Finset.sum_comm
  have hsq (x y : ℝ) : (x-y)^2 = x^2 + y^2 - 2 * (x*y) := by ring
  simp only [hsq,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,ht,hc]
  ring

omit [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ V] hs he in
/-- The second products of the divergence contain only the commutator. -/
theorem interchange [Fintype κ] {A : Type*} [Fintype A] (f : κ → A → ℝ)
    (w : κ → κ → κ → A → ℝ) :
    (∑ i, ∑ j, ∑ a, (f j a * w i j i a - f i a * w i j j a)) =
      ∑ i, ∑ j, ∑ a, f j a * (w i j i a - w j i i a) := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact congrArg (_ - ·) Finset.sum_comm

omit [FiniteDimensional ℝ V] hs he in
/-- Components of a vector tensor in a fixed basis. -/
theorem vector_component (w : Tensor V 1 0) (i : κ) :
    e.repr (vectorEquiv _ w) i = components e 1 0 w (![i],Fin.elim0) := by
  letI := Module.Finite.of_basis e
  have h := vector_components e (vectorEquiv _ w) ![i] Fin.elim0
  rw [LinearEquiv.symm_apply_apply,Basis.dualBasis_apply] at h
  exact h.symm

end Curvature.Optical.PlaneHodge
