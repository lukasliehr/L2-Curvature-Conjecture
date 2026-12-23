import Curvature.Recovery.Datum.FieldProducts
import Curvature.Recovery.Lists.Coefficients

/-!
# The differentiated frame commutator

Lemma `st:fd178-1:frame`. In a vacuum Coulomb frame `[□,d_i]d_S B` is a sum of contracted products
and generators (T) of order `|S|`. A time letter in front of `d_S` is moved to the entry of `B` by
the time rule, and all corrections are products of at least three factors with at most one
exceptional factor. The word rule then adds the letters of `d_l d_P`.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (D Mat Setting operatorComm)
open Connection.Family
open ForcingClasses (contracted_product_word generatorCount)
open LapseWords (dW)
open TimeWord (timeCount time_letter time_words wordCount)

namespace Generators

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {B : Fin 3 → M → Mat}

/-! ### Factors -/

/-- The innermost letter of a nonempty word. -/
theorem letter_split (j : Fin 3) (S : List (Fin 3)) : ∃ (V : List (Fin 3)) (l : Fin 3),
    V.length = S.length ∧ ∀ h : M → ℝ, dW C (j :: S) h = dW C V fun p => C.d h p l := by
  have hS : j :: S ≠ [] := List.cons_ne_nil j S
  refine ⟨(j :: S).dropLast,(j :: S).getLast hS,by simp,fun h => ?_⟩
  exact (congrArg (fun W => dW C W h) (List.dropLast_append_getLast hS).symm).trans
    (dW_append C [(j :: S).getLast hS] (j :: S).dropLast h)

theorem space_factor (α β : Fin 4) (l : Fin 3) :
    spatialEntry C α β l ∈ lists (fieldProducts C B 1 0 1) 1 1 :=
  Listed.of_mem (fieldProducts_single .A nofun rfl nofun
    ⟨[],rfl,_,spatialEntry_mem C α β l,rfl⟩)

theorem timeEntry_mem (α β : Fin 4) : (fun p => C.A 0 p α β) ∈ C.family .time := by
  rw [C.family_time]
  exact ⟨α,β,rfl⟩

theorem time_factor (α β : Fin 4) :
    (fun p => C.A 0 p α β) ∈ lists (fieldProducts C B 1 0 1) 1 1 :=
  Listed.of_mem (fieldProducts_single .A₀ nofun rfl nofun ⟨[],rfl,_,timeEntry_mem α β,rfl⟩)

/-- The entries of `U = Π - A^μ A_μ` are lists of products of two factors. -/
theorem potential_factor (d : GeneratorData C B) (α β : Fin 4) :
    (fun p => reducedPotential C p α β) ∈ lists (fieldProducts C B 2 0 2) 28 1 := by
  refine Listed.mono ((coefficient_lists C d.vacuum d.coulomb).2.2.2.2.1 α β) ?_ le_rfl le_rfl
  have h : C.family conn ⊆ fieldProducts C B 1 0 1 := by
    rw [C.family_union]
    rintro u (hu | hu)
    exacts [fieldProducts_single .A nofun rfl nofun ⟨[],rfl,u,hu,rfl⟩,
      fieldProducts_single .A₀ nofun rfl nofun ⟨[],rfl,u,hu,rfl⟩]
  rw [C.family_prod]
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact fieldProducts_mul (h hu) (h hv)

section Receivers

variable (d : GeneratorData C B) {f : M → ℝ} (hf : f ∈ triple B) (S : List (Fin 3))
include d hf

/-- `T d_S B - d_S TB` -/
theorem first_correction : C.T (dW C S f) - dW C S (C.T f) ∈
    lists (fieldProducts C B 2 0 (S.length + 1)) (wordCount S.length * 2) 1 :=
  Listed.mono (time_letter (triple_smooth d.smooth f hf) S) (timeProducts_subset hf one_le_two)
    le_rfl le_rfl

/-- `T² d_S B - d_S T²B` -/
theorem second_correction : C.T (C.T (dW C S f)) - dW C S (C.T (C.T f)) ∈
    lists (fieldProducts C B 2 1 (S.length + 2)) (timeCount 2 S.length) 1 :=
  Listed.mono (time_words (triple_smooth d.smooth f hf) 2 S) (timeProducts_subset hf le_rfl)
    le_rfl le_rfl

/-- `T d_S B` as a factor. -/
theorem time_word_factor : C.T (dW C S f) ∈
    lists (fieldProducts C B 1 0 (S.length + 1)) (1 + wordCount S.length * 2) 1 := by
  have h : dW C S (C.T f) ∈ lists (fieldProducts C B 1 0 (S.length + 1)) 1 1 :=
    Listed.of_mem (fieldProducts_single .TB nofun (Nat.add_comm _ _) nofun
      ⟨S,rfl,_,⟨f,hf,rfl⟩,rfl⟩)
  have h' := Listed.add h (Listed.mono (first_correction d hf S)
    (fieldProducts_mono one_le_two le_rfl) le_rfl le_rfl)
  rwa [add_sub_cancel] at h'

omit d in
/-- `d_j d_S B` as a factor. -/
theorem word_factor (j : Fin 3) :
    dW C (j :: S) f ∈ lists (fieldProducts C B 1 0 (S.length + 1)) 1 1 :=
  Listed.of_mem (fieldProducts_single .B (fun _ => Nat.succ_pos _) (Nat.zero_add _) nofun
    ⟨j :: S,rfl,f,hf,rfl⟩)

/-! ### The terms of the commutator -/

variable (C B) in
/-- The contracted products and the generators (T). -/
abbrev frameSet (n : ℕ) : Set (M → ℝ) := contracted C B n ∪ productTerms C B n

omit d hf in
theorem higher_list {n N : ℕ} {F : M → ℝ} (h : F ∈ lists (fieldProducts C B 3 1 (n + 3)) N 1) :
    F ∈ lists (frameSet C B n) N 1 :=
  Listed.mono h (subset_union_right.trans subset_union_right) le_rfl le_rfl

omit d hf in
theorem quadratic_list {n : ℕ} {F : M → ℝ} (h : F ∈ quadraticProducts C B n) :
    F ∈ lists (frameSet C B n) 1 1 := Listed.of_mem (.inr (.inl h))

variable (i : Fin 3)

omit d in
/-- `∑_l (A_l)^j_i d_l d_j d_S B` -/
theorem term_space (j : Fin 3) : (∑ l, spatialEntry C j.succ i.succ l *
    fun p => C.d (dW C (j :: S) f) p l) ∈ lists (frameSet C B S.length) 1 1 := by
  obtain ⟨V,a,hV,h⟩ := letter_split (C := C) j S
  refine Listed.of_mem (.inl ⟨[],V,j.succ,i.succ,by rw [List.length_nil,Nat.zero_add,hV],
    fun p => C.d f p a,.inl (.inr ⟨a,f,hf,rfl⟩),?_⟩)
  rw [h f]
  exact funext fun p => Finset.sum_apply p _ _

/-- `∑_l (A_l)^0_i d_l T d_S B` -/
theorem term_boost : (∑ l, spatialEntry C 0 i.succ l * fun p => C.d (C.T (dW C S f)) p l) ∈
    lists (frameSet C B S.length) (1 + 3 * (1 * (wordCount S.length * 2 * (S.length + 1)))) 1 := by
  have hf' := triple_smooth d.smooth f hf
  have hT : SmoothScalar I (C.T f) := hf'.directional (C.smooth 0)
  have hS := dW_smooth C S hT
  have hc := lists_smooth (fieldProducts_smooth d.smooth _ _ _) (first_correction d hf S)
  have h₁ : (∑ l, spatialEntry C 0 i.succ l * fun p => C.d (dW C S (C.T f)) p l) ∈
      lists (frameSet C B S.length) 1 1 :=
    Listed.of_mem (.inl ⟨[],S,0,i.succ,by rw [List.length_nil,Nat.zero_add],C.T f,
      .inr ⟨f,hf,rfl⟩,funext fun p => Finset.sum_apply p _ _⟩)
  have h₂ (l : Fin 3) := higher_list (lists_product (k₀ := 3) (e₀ := 1) (n₀ := S.length + 3)
    (space_factor (C := C) (B := B) 0 i.succ l)
    (fieldProducts_letter d.smooth (first_correction d hf S) l) le_rfl zero_le_one (by omega))
  refine (congrArg (· ∈ lists _ _ 1) ?_).mpr (Listed.add h₁ (Listed.sum_fin h₂))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_add]
  refine congrArg (spatialEntry C 0 i.succ l * ·) (funext fun p => ?_)
  have h := Connection.action_add (X := C.e l.succ) hS hc p
  refine (congrArg (fun F => D I (C.e l.succ) F p) (funext fun q => ?_)).trans h
  exact (add_sub_cancel _ _).symm

/-- `q^j_i T d_j d_S B` -/
theorem term_rotation (j : Fin 3) : (fun p => C.A 0 p j.succ i.succ) * C.T (dW C (j :: S) f) ∈
    lists (frameSet C B S.length) (1 + 1 * (wordCount (S.length + 1) * 2)) 1 := by
  obtain ⟨V,a,hV,h⟩ := letter_split (C := C) j S
  have h₁ : (fun p => C.A 0 p j.succ i.succ) * dW C (j :: S) (C.T f) ∈
      lists (frameSet C B S.length) 1 1 := by
    refine quadratic_list (.inl ⟨0,S.length,Nat.zero_add _,.inl (.inl (.inl
      (mul_mem_mul ⟨[],rfl,_,timeEntry_mem _ _,rfl⟩ ?_)))⟩)
    exact ⟨V,hV,_,.inl (.inl (.inl ⟨a,C.T f,⟨f,hf,rfl⟩,rfl⟩)),h _⟩
  have h₂ := higher_list (lists_product (k₀ := 3) (e₀ := 1) (n₀ := S.length + 3)
    (time_factor (C := C) (B := B) j.succ i.succ) (first_correction d hf (j :: S)) le_rfl
      zero_le_one (by rw [List.length_cons]; omega))
  have h₃ := Listed.add h₁ h₂
  rwa [← mul_add,add_sub_cancel] at h₃

/-- `a_i T² d_S B` -/
theorem term_accel : C.a i * C.T (C.T (dW C S f)) ∈
    lists (frameSet C B S.length) (1 + 1 * timeCount 2 S.length) 1 := by
  have ha : C.a i ∈ C.family .accel := by
    rw [C.family_accel]
    exact ⟨i,rfl⟩
  have h₁ : C.a i * dW C S (C.T (C.T f)) ∈ lists (frameSet C B S.length) 1 1 :=
    quadratic_list (.inl ⟨0,S.length,Nat.zero_add _,.inl (.inl (.inr
      (mul_mem_mul ⟨[],rfl,_,ha,rfl⟩ ⟨S,rfl,_,⟨_,⟨f,hf,rfl⟩,rfl⟩,rfl⟩)))⟩)
  have hF : C.a i ∈ lists (fieldProducts C B 1 0 1) 1 1 := Listed.of_mem
    (fieldProducts_single .A₀ nofun rfl nofun ⟨[],rfl,_,accel_subset_time C ha,rfl⟩)
  have h₂ := higher_list (lists_product (k₀ := 3) (e₀ := 1) (n₀ := S.length + 3) hF
    (second_correction d hf S) le_rfl le_rfl (by omega))
  have h₃ := Listed.add h₁ h₂
  rwa [← mul_add,add_sub_cancel] at h₃

/-- `T(A₀)^0_i T d_S B` -/
theorem term_time_boost : C.T (fun p => C.A 0 p 0 i.succ) * C.T (dW C S f) ∈
    lists (frameSet C B S.length) (1 + 1 * (wordCount S.length * 2)) 1 := by
  have hA : C.T (fun p => C.A 0 p 0 i.succ) ∈ C.TSet (C.family .time) :=
    ⟨_,timeEntry_mem _ _,rfl⟩
  have h₁ : C.T (fun p => C.A 0 p 0 i.succ) * dW C S (C.T f) ∈
      lists (frameSet C B S.length) 1 1 := by
    rw [mul_comm]
    exact quadratic_list (.inl ⟨S.length,0,Nat.add_zero _,.inl (.inr
      (mul_mem_mul ⟨S,rfl,_,.inr ⟨f,hf,rfl⟩,rfl⟩ ⟨[],rfl,_,hA,rfl⟩))⟩)
  have hF : C.T (fun p => C.A 0 p 0 i.succ) ∈ lists (fieldProducts C B 1 1 2) 1 1 :=
    Listed.of_mem (fieldProducts_single .TA₀ nofun rfl (fun _ => le_rfl) ⟨[],rfl,_,hA,rfl⟩)
  have h₂ := higher_list (lists_product (k₀ := 3) (e₀ := 1) (n₀ := S.length + 3) hF
    (first_correction d hf S) le_rfl le_rfl (by omega))
  have h₃ := Listed.add h₁ h₂
  rwa [← mul_add,add_sub_cancel] at h₃

omit d in
/-- `T(A₀)^j_i d_j d_S B` -/
theorem term_time_rotation (j : Fin 3) :
    C.T (fun p => C.A 0 p j.succ i.succ) * dW C (j :: S) f ∈ lists (frameSet C B S.length) 1 1 := by
  obtain ⟨V,a,hV,h⟩ := letter_split (C := C) j S
  rw [mul_comm]
  exact quadratic_list (.inl ⟨S.length,0,Nat.add_zero _,.inl (.inr (mul_mem_mul
    ⟨V,hV,_,.inl (.inr ⟨a,f,hf,rfl⟩),h f⟩ ⟨[],rfl,_,⟨_,timeEntry_mem _ _,rfl⟩,rfl⟩))⟩)

/-- `U^0_i T d_S B` -/
theorem term_potential : (fun p => reducedPotential C p 0 i.succ) * C.T (dW C S f) ∈
    lists (frameSet C B S.length) (28 * (1 + wordCount S.length * 2)) 1 :=
  higher_list (lists_product (potential_factor d 0 i.succ) (time_word_factor d hf S) le_rfl
    zero_le_one (by omega))

/-- `U^j_i d_j d_S B` -/
theorem term_potential_rotation (j : Fin 3) :
    (fun p => reducedPotential C p j.succ i.succ) * dW C (j :: S) f ∈
      lists (frameSet C B S.length) (28 * 1) 1 :=
  higher_list (lists_product (potential_factor d j.succ i.succ) (word_factor hf S j) le_rfl
    zero_le_one (by omega))

/-! ### The commutator on `d_S B` -/

omit d hf in
/-- The number of terms of `[□,d_i]d_S B` for `|S| = n`. -/
def frameTerms (n : ℕ) : ℕ :=
  2 * 3 + 2 * (1 + 3 * (1 * (wordCount n * 2 * (n + 1)))) +
    2 * (3 * (1 + 1 * (wordCount (n + 1) * 2))) + 2 * (1 + 1 * timeCount 2 n) +
      (1 + 1 * (wordCount n * 2)) + 3 + 28 * (1 + wordCount n * 2) + 3 * 28

omit d hf in
/-- The formula for the commutator in terms of the entries of the connection. -/
theorem commutator_formula (d : GeneratorData C B) {u : M → ℝ} (hu : SmoothScalar I u) :
    operatorComm C.box (fun h q => C.d h q i) u =
      (2:ℝ) • (∑ j : Fin 3, ∑ l, spatialEntry C j.succ i.succ l *
          fun p => C.d (fun q => C.d u q j) p l) +
        (2:ℝ) • (∑ l, spatialEntry C 0 i.succ l * fun p => C.d (C.T u) p l) -
        (2:ℝ) • (∑ j : Fin 3, (fun p => C.A 0 p j.succ i.succ) * C.T fun q => C.d u q j) -
        (2:ℝ) • (C.a i * C.T (C.T u)) -
        C.T (fun p => C.A 0 p 0 i.succ) * C.T u -
        (∑ j : Fin 3, C.T (fun p => C.A 0 p j.succ i.succ) * fun q => C.d u q j) +
        (fun p => reducedPotential C p 0 i.succ) * C.T u +
        ∑ j : Fin 3, (fun p => reducedPotential C p j.succ i.succ) * fun q => C.d u q j := by
  funext p
  have hU (l : Fin 4) : (C.Q p - C.squareA p) l i.succ =
      -C.T (fun q => C.A 0 q l i.succ) p + reducedPotential C p l i.succ := by
    rw [C.box_frame_first,add_sub_assoc]
    rfl
  have hk (l : Fin 3) : C.k l i p = -spatialEntry C 0 i.succ l p := by
    rw [spatialEntry,(C.spatial_boost l i p).1,neg_neg]
  have hr (l j : Fin 3) : C.r l p j i = spatialEntry C j.succ i.succ l p := rfl
  have hq (j : Fin 3) : C.q p j i = C.A 0 p j.succ i.succ := rfl
  have hs : ∑ l : Fin 4, (C.Q p - C.squareA p) l i.succ * D I (C.e l) u p =
      (-C.T (fun q => C.A 0 q 0 i.succ) p + reducedPotential C p 0 i.succ) * C.T u p +
        ∑ j : Fin 3, (-C.T (fun q => C.A 0 q j.succ i.succ) p +
          reducedPotential C p j.succ i.succ) * C.d u p j := by
    simp only [hU]
    exact Fin.sum_univ_succ _
  rw [C.box_frame d.vacuum hu i p,C.box_frame_second hu i p,hs]
  simp only [hk,hr,hq,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,
    Fin.sum_univ_three]
  ring

omit d hf [TopologicalSpace M] in
theorem listed_two {T : Set (M → ℝ)} {N : ℕ} {F : M → ℝ} (h : F ∈ lists T N 1) :
    (2:ℝ) • F ∈ lists T (2 * N) 1 := by
  rw [two_smul,two_mul]
  exact Listed.add h h

/-- `[□,d_i]d_S B` is a sum of contracted products and generators (T) of the order `|S|`. -/
theorem commutator_list : operatorComm C.box (fun h q => C.d h q i) (dW C S f) ∈
    lists (frameSet C B S.length) (frameTerms S.length) 1 := by
  rw [commutator_formula i d (dW_smooth C S (triple_smooth d.smooth f hf))]
  have h₁ := listed_two (Listed.sum_fin fun j => term_space (C := C) hf S i j)
  have h₂ := listed_two (term_boost d hf S i)
  have h₃ := listed_two (Listed.sum_fin fun j => term_rotation d hf S i j)
  have h₄ := listed_two (term_accel d hf S i)
  have h₅ := term_time_boost d hf S i
  have h₆ := Listed.sum_fin fun j => term_time_rotation (C := C) hf S i j
  have h₇ := term_potential d hf S i
  have h₈ := Listed.sum_fin fun j => term_potential_rotation d hf S i j
  exact Listed.mono (Listed.add (Listed.add (Listed.sub (Listed.sub (Listed.sub (Listed.sub
    (Listed.add h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈) subset_rfl le_rfl le_rfl

end Receivers

/-- The number of terms in the lemma. -/
def frameCount (m : ℕ) : ℕ := (∑ n ∈ Finset.range m, frameTerms n) * generatorCount m

/-- **Lemma** `st:fd178-1:frame`. For `|P| + |S| + 1 = m` every entry of `d_l d_P [□,d_i] d_S B` is
a sum of at most `frameCount m` generators (Q) and (T) of order `m` with coefficients of modulus at
most one. The generators (Q) are contracted products. -/
theorem frame_commutator (d : GeneratorData C B) {m : ℕ} (i l : Fin 3) (P S : List (Fin 3))
    (h : P.length + S.length + 1 = m) {f : M → ℝ} (hf : f ∈ triple B) :
    dW C (l :: P) (operatorComm C.box (fun h q => C.d h q i) (dW C S f)) ∈
      lists (contracted C B m ∪ productTerms C B m) (frameCount m) 1 ∧
    dW C (l :: P) (operatorComm C.box (fun h q => C.d h q i) (dW C S f)) ∈
      lists (contractions C B m ∪ productTerms C B m) (frameCount m) 1 := by
  have h₁ := contracted_product_word d.smooth (m := m) (l :: P)
    (by rw [List.length_cons]; omega) (commutator_list d hf S i)
  have h₂ : frameTerms S.length * generatorCount m ≤ frameCount m :=
    Nat.mul_le_mul_right _ (Finset.single_le_sum (f := frameTerms) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega)))
  exact ⟨Listed.mono h₁ subset_rfl h₂ le_rfl,
    Listed.mono h₁ (union_subset_union_left _ subset_union_left) h₂ le_rfl⟩

end Generators

end Curvature.Recovery
