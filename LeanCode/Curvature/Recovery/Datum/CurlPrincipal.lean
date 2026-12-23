import Curvature.Recovery.Datum.FrontLetter
import Curvature.Recovery.Generators

/-!
# Derivatives of a contracted product and of a skew product

Lemma `st:fd178-1:curl-principal`. A word `d_P` is distributed over the two factors with the same
choice of positions for every `j`, respectively in both products of the skew form. Moving the
displayed letter to the front gives a generator (Q) for each choice. The commutators are products of
an entry of a jet of `A` with a jet of the same function, so that every error has three factors of
total degree `m+3`.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (D Mat Setting)
open Connection.Words (part part_length)
open LapseWords (dW)

namespace Generators

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {B : Fin 3 → M → Mat}

/-! ### Products of three factors -/

variable (C B) in
/-- The receivers `A, dB, TB`. -/
abbrev receivers : Set (M → ℝ) := C.family .space ∪ C.dSet (triple B) ∪ C.TSet (triple B)

theorem receivers_smooth (hB : ∀ l α β, SmoothScalar I fun p => B l p α β) :
    ∀ f ∈ receivers C B, SmoothScalar I f := by
  rintro f ((hf | hf) | hf)
  · exact (C.isFamily _).smooth f hf
  · exact gradient_smooth (triple_smooth hB) f hf
  · exact entries_smooth hB .TB f hf

/-- A derivative of order `h` of a receiver has the degree `h+1`. -/
theorem receiver_field (V : List (Fin 3)) {y : M → ℝ} (hy : y ∈ receivers C B) :
    ∃ (x : Field) (h : ℕ), x.exceptional = false ∧ (x = .B → 1 ≤ h) ∧
      x.degree + h = V.length + 1 ∧ dW C V y ∈ jets C h (x.entries C B) := by
  rcases hy with (hy | ⟨i,u,hu,rfl⟩) | hy
  · exact ⟨.A,V.length,rfl,by simp,Nat.add_comm _ _,V,rfl,y,hy,rfl⟩
  · refine ⟨.B,V.length + 1,rfl,fun _ => Nat.succ_pos _,Nat.zero_add _,V ++ [i],by simp,u,hu,?_⟩
    exact (dW_append C [i] V u).symm
  · exact ⟨.TB,V.length,rfl,by simp,Nat.add_comm _ _,V,rfl,y,hy,rfl⟩

/-- Two factors from `A` and one receiver give a higher product. -/
theorem higher_member {m : ℕ} (U U' V : List (Fin 3)) (h : U.length + U'.length + V.length = m)
    {f f' y : M → ℝ} (hf : f ∈ C.family .space) (hf' : f' ∈ C.family .space)
    (hy : y ∈ receivers C B) :
    (fun p => dW C U f p * (dW C U' f' p * dW C V y p)) ∈ higherProducts C B m := by
  obtain ⟨x,k,h₁,h₂,h₃,h₄⟩ := receiver_field V hy
  refine ⟨[(.A,U.length),(.A,U'.length),(x,k)],by simp,?_,?_,?_,?_⟩
  · simpa using h₂
  · change 1 + U.length + (1 + U'.length + (x.degree + k + 0)) = m + 3
    omega
  · have hA : Field.exceptional .A = false := rfl
    simp [h₁,hA]
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact ⟨_,⟨U,rfl,f,hf,rfl⟩,_,⟨_,⟨U',rfl,f',hf',rfl⟩,_,h₄,rfl⟩,rfl⟩

/-- The products of a commutator with a further factor. -/
theorem front_products {m n : ℕ} (U S : List (Fin 3)) (h : U.length + n + S.length = m)
    {f y : M → ℝ} (hf : f ∈ C.family .space) (hy : y ∈ receivers C B) :
    ({dW C U f} : Set (M → ℝ)) * frontProducts C n {dW C S y} ⊆ higherProducts C B m := by
  rintro _ ⟨_,rfl,_,⟨U',V,-,hn,j,α,β,_,rfl,rfl⟩,rfl⟩
  have h := higher_member (m := m) U U' (V ++ S) (by rw [List.length_append]; omega) hf
    (spatialEntry_mem C α β j) hy
  rw [dW_append] at h
  exact h

/-- The products of a commutator on an entry of `A` with a receiver. -/
theorem front_receiver {m n : ℕ} (V S : List (Fin 3)) (h : V.length + n + S.length = m)
    {f y : M → ℝ} (hf : f ∈ C.family .space) (hy : y ∈ receivers C B) :
    ({dW C V y} : Set (M → ℝ)) * frontProducts C n {dW C S f} ⊆ higherProducts C B m := by
  rintro _ ⟨_,rfl,_,⟨U',W,-,hn,j,α,β,_,rfl,rfl⟩,rfl⟩
  have h := higher_member (m := m) U' (W ++ S) V (by rw [List.length_append]; omega)
    (spatialEntry_mem C α β j) hf hy
  rw [dW_append] at h
  refine (congrArg (· ∈ higherProducts C B m) (funext fun p => ?_)).mpr h
  exact mul_comm (dW C V y p) _ |>.trans (mul_assoc _ _ _)

/-! ### The two rows -/

/-- The number of terms. The coefficients have modulus at most one. -/
def principalCount (m : ℕ) : ℕ := 2 ^ m * (1 + 24 * m * 2 ^ m)

theorem commutator_count {n m : ℕ} (h : n ≤ m) : 6 * n * 2 ^ n ≤ 6 * m * 2 ^ m :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 6 h) (Nat.pow_le_pow_right two_pos h)

variable (hB : ∀ l α β, SmoothScalar I fun p => B l p α β) {m : ℕ}
include hB

/-- One choice of positions in the contracted product. -/
theorem contracted_choice (U V S : List (Fin 3)) (α β : Fin 4)
    (h : U.length + V.length + S.length = m) {y : M → ℝ} (hy : y ∈ receivers C B) :
    (fun p => ∑ j, dW C U (spatialEntry C α β j) p * dW C V (fun q => C.d (dW C S y) q j) p) ∈
      lists (contracted C B m ∪ higherProducts C B m) (1 + 18 * m * 2 ^ m) 1 := by
  have hs : SmoothScalar I (dW C S y) := dW_smooth C S (receivers_smooth hB y hy)
  have h₁ : (fun p => ∑ j, dW C U (spatialEntry C α β j) p * C.d (dW C (V ++ S) y) p j) ∈
      contracted C B m := ⟨U,V ++ S,α,β,by rw [List.length_append]; omega,y,hy,rfl⟩
  have h₂ (j : Fin 3) : (fun p => dW C U (spatialEntry C α β j) p *
      (dW C V (fun q => C.d (dW C S y) q j) p - C.d (dW C V (dW C S y)) p j)) ∈
        lists (contracted C B m ∪ higherProducts C B m) (6 * m * 2 ^ m) 1 := by
    have h' := lists_mul (Listed.of_mem (mem_singleton (dW C U (spatialEntry C α β j))))
      (front_letter (C := C) V j hs)
    rw [one_mul,mul_one] at h'
    exact lists_mono ((front_products U S h (spatialEntry_mem C α β j) hy).trans subset_union_right)
      (commutator_count (by omega)) le_rfl h'
  have h₃ := Listed.add (Listed.of_mem (.inl h₁)) (Listed.sum_fin h₂)
  refine (congrArg₂ (fun F N => F ∈ lists (contracted C B m ∪ higherProducts C B m) N 1)
    (funext fun p => ?_) (by ring)).mpr h₃
  rw [Pi.add_apply,Finset.sum_apply p Finset.univ (fun j p => dW C U (spatialEntry C α β j) p *
    (dW C V (fun q => C.d (dW C S y) q j) p - C.d (dW C V (dW C S y)) p j)),dW_append,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Moving the two displayed letters of one product of the skew form. The error has two terms, each
with one commutator. -/
theorem move_letters (U V : List (Fin 3)) (i j : Fin 3) (h : U.length + V.length + 1 = m)
    {w f : M → ℝ} (hw : w ∈ C.family .space ∪ C.dSet (triple B)) (hf : f ∈ C.family .space) :
    (fun p => dW C U (fun q => C.d w q i) p * dW C V (fun q => C.d f q j) p -
      C.d (dW C U w) p i * C.d (dW C V f) p j) ∈
        lists (higherProducts C B m) (12 * m * 2 ^ m) 1 := by
  have hs := receivers_smooth hB w (.inl hw)
  have hs' : SmoothScalar I f := (C.isFamily _).smooth f hf
  have h₁ := lists_mul (Listed.of_mem (mem_singleton (dW C (V ++ [j]) f)))
    (front_letter (C := C) U i hs)
  have h₂ := lists_mul (Listed.of_mem (mem_singleton (dW C (i :: U) w)))
    (front_letter (C := C) V j hs')
  rw [one_mul,mul_one] at h₁ h₂
  have h₃ := Listed.add
    (lists_mono (front_products (m := m) (n := U.length) (V ++ [j]) []
      (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) hf (.inl hw))
      (commutator_count (m := m) (by omega)) le_rfl h₁)
    (lists_mono (front_receiver (m := m) (n := V.length) (i :: U) []
      (by simp only [List.length_cons,List.length_nil]; omega) hf (.inl hw))
      (commutator_count (m := m) (by omega)) le_rfl h₂)
  refine (congrArg₂ (fun F N => F ∈ lists (higherProducts C B m) N 1)
    (funext fun p => ?_) (by ring)).mpr h₃
  rw [Pi.add_apply,dW_append]
  change _ = dW C V (fun q => C.d f q j) p * _ + C.d (dW C U w) p i * _
  ring

/-- One choice of positions in the skew product. -/
theorem skew_choice (U V : List (Fin 3)) (i j : Fin 3) (h : U.length + V.length + 1 = m)
    {w f : M → ℝ} (hw : w ∈ C.family .space ∪ C.dSet (triple B)) (hf : f ∈ C.family .space) :
    (fun p => dW C U (fun q => C.d w q i) p * dW C V (fun q => C.d f q j) p -
      dW C U (fun q => C.d w q j) p * dW C V (fun q => C.d f q i) p) ∈
        lists (skew C B m ∪ higherProducts C B m) (1 + 24 * m * 2 ^ m) 1 := by
  have h₁ : (fun p => C.d (dW C U w) p i * C.d (dW C V f) p j -
      C.d (dW C U w) p j * C.d (dW C V f) p i) ∈ skew C B m := ⟨U,V,i,j,h,w,hw,f,hf,rfl⟩
  have h₂ := (Listed.sub (move_letters hB U V i j h hw hf) (move_letters hB U V j i h hw hf)).mono
    (subset_union_right (s := skew C B m)) le_rfl le_rfl
  have h₃ := Listed.add (Listed.of_mem (.inl h₁)) h₂
  refine (congrArg₂ (fun F N => F ∈ lists (skew C B m ∪ higherProducts C B m) N 1)
    (funext fun p => ?_) (by ring)).mpr h₃
  rw [Pi.add_apply,Pi.sub_apply]
  ring

omit [TopologicalSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] hB in
/-- The sum over the choices of positions. -/
theorem sum_choices {S : Set (M → ℝ)} {n N : ℕ} (hn : n ≤ m) (hN : N ≤ 1 + 24 * m * 2 ^ m)
    {F : (Fin n → Fin 2) → M → ℝ} (h : ∀ σ, F σ ∈ lists S N 1) :
    (fun p => ∑ σ, F σ p) ∈ lists S (principalCount m) 1 := by
  have h' := Listed.sum h
  have he : ∑ σ, F σ = fun p => ∑ σ, F σ p := funext fun p => Finset.sum_apply p Finset.univ F
  rw [he] at h'
  refine lists_mono subset_rfl ?_ le_rfl h'
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    smul_eq_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) hN

/-- **Lemma** `st:fd178-1:curl-principal`, the contracted row. Every choice of positions gives one
contracted generator, and all the errors are products of three factors. -/
theorem contracted_word (P R S : List (Fin 3)) (α β : Fin 4)
    (h : P.length + R.length + S.length = m) {y : M → ℝ} (hy : y ∈ receivers C B) :
    dW C P (fun p => ∑ j, dW C R (spatialEntry C α β j) p * C.d (dW C S y) p j) ∈
      lists (contracted C B m ∪ higherProducts C B m) (principalCount m) 1 := by
  have hs : SmoothScalar I (dW C S y) := dW_smooth C S (receivers_smooth hB y hy)
  have hA (j : Fin 3) := dW_smooth C R (spatialEntry_smooth C α β j)
  have hd (j : Fin 3) : SmoothScalar I fun p => C.d (dW C S y) p j :=
    hs.directional (C.smooth j.succ)
  have hc (σ : Fin P.length → Fin 2) := contracted_choice hB (part P σ 0 ++ R) (part P σ 1) S α β
    (m := m) (by
      have := part_length P σ
      rw [Fin.sum_univ_two] at this
      rw [List.length_append]
      omega) hy
  have h' := sum_choices (m := m) (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right m (by norm_num : 18 ≤ 24))) 1) hc
  refine (congrArg (· ∈ lists _ (principalCount m) 1) (funext fun p => ?_)).mpr h'
  rw [dW_sum C P Finset.univ (fun j => (hA j).mul (hd j)) p,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dW_mul C P (hA j) (hd j) p]
  exact Finset.sum_congr rfl fun σ _ => by rw [dW_append]

/-- **Lemma** `st:fd178-1:curl-principal`, the skew row. -/
theorem skew_word (P : List (Fin 3)) (i j : Fin 3) (h : P.length + 1 = m) {w f : M → ℝ}
    (hw : w ∈ C.family .space ∪ C.dSet (triple B)) (hf : f ∈ C.family .space) :
    dW C P (fun p => C.d w p i * C.d f p j - C.d w p j * C.d f p i) ∈
      lists (skew C B m ∪ higherProducts C B m) (principalCount m) 1 := by
  have hs (l : Fin 3) : SmoothScalar I fun p => C.d w p l :=
    (receivers_smooth hB w (.inl hw)).directional (C.smooth l.succ)
  have hs' (l : Fin 3) : SmoothScalar I fun p => C.d f p l :=
    ((C.isFamily _).smooth f hf).directional (C.smooth l.succ)
  have hc (σ : Fin P.length → Fin 2) := skew_choice hB (part P σ 0) (part P σ 1) i j (m := m) (by
      have := part_length P σ
      rw [Fin.sum_univ_two] at this
      omega) hw hf
  have h' := sum_choices (m := m) (by omega) le_rfl hc
  refine (congrArg (· ∈ lists _ (principalCount m) 1) (funext fun p => ?_)).mpr h'
  rw [dW_sub C P ((hs i).mul (hs' j)) ((hs j).mul (hs' i)) p,dW_mul C P (hs i) (hs' j) p,
    dW_mul C P (hs j) (hs' i) p,← Finset.sum_sub_distrib]

/-- **Lemma** `st:fd178-1:curl-principal`. Both expressions belong to the constant real span of (Q)
and (T), with at most `principalCount m` terms and with coefficients of modulus at most one. -/
theorem curl_principal :
    (∀ (P R S : List (Fin 3)) (α β : Fin 4), P.length + R.length + S.length = m →
      ∀ y ∈ C.family .space ∪ C.dSet (triple B) ∪ C.TSet (triple B),
        dW C P (fun p => ∑ j, dW C R (spatialEntry C α β j) p * C.d (dW C S y) p j) ∈
          lists (contractions C B m ∪ productTerms C B m) (principalCount m) 1) ∧
    ∀ (P : List (Fin 3)) (i j : Fin 3), P.length + 1 = m →
      ∀ w ∈ C.family .space ∪ C.dSet (triple B), ∀ f ∈ C.family .space,
        dW C P (fun p => C.d w p i * C.d f p j - C.d w p j * C.d f p i) ∈
          lists (contractions C B m ∪ productTerms C B m) (principalCount m) 1 :=
  ⟨fun P R S α β h _ hy => lists_mono (union_subset_union subset_union_left subset_union_right)
      le_rfl le_rfl (contracted_word hB P R S α β h hy),
    fun P i j h _ hw _ hf => lists_mono (union_subset_union subset_union_right subset_union_right)
      le_rfl le_rfl (skew_word hB P i j h hw hf)⟩

end Generators

end Curvature.Recovery
