import Curvature.Recovery.Datum.CurlPrincipal

/-!
# Spatial derivatives of the products (T)

For Lemmas `st:fd178-1:curl-tables`, `st:fd178-1:leaf` and `st:fd178-1:curl`. The family (T) is
stable. A spatial derivative of a generator (T) of the order `m` is a sum of at most `m+3`
generators (T) of the order `m+1` with coefficients one, since it raises the order of one factor.
A word of length `j` therefore maps the lists over (T) of the order `m` to lists of the order `m+j`.
Up to products (T), the same holds for the contracted generators.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery.ForcingClasses

open Connection (D Mat Setting)
open Generators
open LapseWords (dW)

/-! ### Lists of factors -/

/-- The conditions on the factors of a higher product of the total degree `m+3`. -/
def Admissible (m : ℕ) (L : List (Field × ℕ)) : Prop :=
  3 ≤ L.length ∧ (∀ x ∈ L, x.1 = .B → 1 ≤ x.2) ∧
    (L.map fun x => x.1.degree + x.2).sum = m + 3 ∧ (L.countP fun x => x.1.exceptional) ≤ 1

instance (m : ℕ) (L : List (Field × ℕ)) : Decidable (Admissible m L) := by
  unfold Admissible
  infer_instance

/-- Every factor has a positive degree. -/
theorem Admissible.length_le {m : ℕ} {L : List (Field × ℕ)} (h : Admissible m L) :
    L.length ≤ m + 3 := by
  rw [← h.2.2.1,← L.length_map (f := fun x : Field × ℕ => x.1.degree + x.2)]
  refine List.length_le_sum_of_one_le _ fun i hi => ?_
  obtain ⟨⟨x,k⟩,hx,rfl⟩ := List.mem_map.mp hi
  have hB := h.2.1 _ hx
  cases x <;> simp only [Field.degree,reduceCtorEq,false_implies,true_implies] at hB ⊢ <;> omega

/-- The order of one factor is raised by one. -/
inductive Raised : List (Field × ℕ) → List (Field × ℕ) → Prop
  | head (x : Field × ℕ) (L : List (Field × ℕ)) : Raised (x :: L) ((x.1,x.2 + 1) :: L)
  | tail (x : Field × ℕ) {L L' : List (Field × ℕ)} (h : Raised L L') : Raised (x :: L) (x :: L')

theorem Raised.spec {L L' : List (Field × ℕ)} (h : Raised L L') : L'.length = L.length ∧
    ((∀ x ∈ L, x.1 = .B → 1 ≤ x.2) → ∀ x ∈ L', x.1 = .B → 1 ≤ x.2) ∧
    (L'.map fun x => x.1.degree + x.2).sum = (L.map fun x => x.1.degree + x.2).sum + 1 ∧
    (L'.countP fun x => x.1.exceptional) = L.countP fun x => x.1.exceptional := by
  induction h with
  | head x L =>
    refine ⟨rfl,fun h y hy => ?_,?_,?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact fun _ => Nat.succ_pos _
      · exact h y (List.mem_cons_of_mem _ hy)
    · simp only [List.map_cons,List.sum_cons]
      omega
    · simp only [List.countP_cons]
  | tail x h ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    refine ⟨by rw [List.length_cons,List.length_cons,h₁],fun h y hy => ?_,?_,?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact h _ List.mem_cons_self
      · exact h₂ (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy
    · simp only [List.map_cons,List.sum_cons,h₃]
      omega
    · simp only [List.countP_cons,h₄]

theorem Raised.admissible {m : ℕ} {L L' : List (Field × ℕ)} (h : Raised L L')
    (hL : Admissible m L) : Admissible (m + 1) L' := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.spec
  refine ⟨hL.1.trans_eq h₁.symm,h₂ hL.2.1,?_,h₄.trans_le hL.2.2.2⟩
  rw [h₃,hL.2.2.1]

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- The products with one derivative of the order `h` of an entry of `X` for each pair `(X,h)`. -/
def factorProducts (C : Setting I g t) (B : Fin 3 → M → Mat) (L : List (Field × ℕ)) :
    Set (M → ℝ) := (L.map fun x => jets C x.2 (x.1.entries C B)).prod

variable {C : Setting I g t} {B : Fin 3 → M → Mat} {m : ℕ} {F : M → ℝ}

theorem mem_higher_iff : F ∈ higherProducts C B m ↔
    ∃ L, Admissible m L ∧ F ∈ factorProducts C B L :=
  ⟨fun ⟨L,h₁,h₂,h₃,h₄,h⟩ => ⟨L,⟨h₁,h₂,h₃,h₄⟩,h⟩,fun ⟨L,⟨h₁,h₂,h₃,h₄⟩,h⟩ => ⟨L,h₁,h₂,h₃,h₄,h⟩⟩

theorem factorProducts_cons (x : Field × ℕ) (L : List (Field × ℕ)) :
    factorProducts C B (x :: L) = jets C x.2 (x.1.entries C B) * factorProducts C B L := by
  rw [factorProducts,List.map_cons,List.prod_cons]
  rfl

/-! ### Jets -/

section Jets

variable {S S' : Set (M → ℝ)} {r : ℕ} {f : M → ℝ}

theorem jet_zero (h : f ∈ S) : f ∈ jets C 0 S := ⟨[],rfl,f,h,rfl⟩

theorem jet_mono (h : S ⊆ S') : jets C r S ⊆ jets C r S' := by
  rintro _ ⟨W,hW,u,hu,rfl⟩
  exact ⟨W,hW,u,h hu,rfl⟩

/-- The innermost derivative of a member of `dS` counts as a letter. -/
theorem jet_gradient : jets C r (C.dSet S) ⊆ jets C (r + 1) S := by
  rintro _ ⟨W,rfl,_,⟨i,u,hu,rfl⟩,rfl⟩
  exact ⟨W ++ [i],by simp,u,hu,(dW_append C [i] W u).symm⟩

theorem jet_derive (h : f ∈ jets C r S) (i : Fin 3) : (fun p => C.d f p i) ∈ jets C (r + 1) S := by
  obtain ⟨W,rfl,u,hu,rfl⟩ := h
  exact ⟨i :: W,rfl,u,hu,rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem union_smooth (h : ∀ u ∈ S, SmoothScalar I u) (h' : ∀ u ∈ S', SmoothScalar I u) :
    ∀ u ∈ S ∪ S', SmoothScalar I u := fun u hu => hu.elim (h u) (h' u)

/-- The derivative of a product of a member of `S` and a member of `S'`. -/
theorem product_rule {Q : Set (M → ℝ)} {N N' : ℕ} (hS : ∀ u ∈ S, SmoothScalar I u)
    (hS' : ∀ u ∈ S', SmoothScalar I u) (h : f ∈ S * S') (i : Fin 3)
    (h₁ : ∀ u ∈ S, ∀ v ∈ S', (fun p => C.d u p i * v p) ∈ lists Q N 1)
    (h₂ : ∀ u ∈ S, ∀ v ∈ S', (fun p => u p * C.d v p i) ∈ lists Q N' 1) :
    (fun p => C.d f p i) ∈ lists Q (N + N') 1 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  have he : (fun p => C.d (u * v) p i) =
      (fun p => C.d u p i * v p) + fun p => u p * C.d v p i :=
    funext fun p => Connection.action_mul (hS u hu) (hS' v hv) p
  change (fun p => C.d (u * v) p i) ∈ _
  rw [he]
  exact Listed.add (h₁ u hu v hv) (h₂ u hu v hv)

/-- The derivative of a product of two jets. -/
theorem jets_mul_derive {Q : Set (M → ℝ)} {s : ℕ} (hS : ∀ u ∈ S, SmoothScalar I u)
    (hS' : ∀ u ∈ S', SmoothScalar I u) (h₁ : jets C (r + 1) S * jets C s S' ⊆ Q)
    (h₂ : jets C r S * jets C (s + 1) S' ⊆ Q) (h : f ∈ jets C r S * jets C s S') (i : Fin 3) :
    (fun p => C.d f p i) ∈ lists Q 2 1 :=
  product_rule (jets_smooth hS r) (jets_smooth hS' s) h i
    (fun _ hu v hv => Listed.of_mem (h₁ ⟨_,jet_derive hu i,v,hv,rfl⟩))
    fun u hu _ hv => Listed.of_mem (h₂ ⟨u,hu,_,jet_derive hv i,rfl⟩)

end Jets

/-! ### One derivative -/

section Derive

variable (hB : ∀ l α β, SmoothScalar I fun p => B l p α β)
include hB

theorem factorProducts_smooth (L : List (Field × ℕ)) :
    ∀ f ∈ factorProducts C B L, SmoothScalar I f := by
  refine prod_smooth _ fun S hS => ?_
  obtain ⟨x,-,rfl⟩ := List.mem_map.mp hS
  exact jets_smooth (entries_smooth hB x.1) x.2

/-- The derivative of a product of `b` factors has `b` terms. -/
theorem factor_derive (i : Fin 3) (L : List (Field × ℕ)) (h : F ∈ factorProducts C B L) :
    (fun p => C.d F p i) ∈
      lists {f | ∃ L', Raised L L' ∧ f ∈ factorProducts C B L'} L.length 1 := by
  induction L generalizing F with
  | nil =>
    obtain rfl : F = fun _ => 1 := h
    have he : (fun p => C.d (fun _ => 1) p i) = 0 :=
      funext fun p => Connection.action_const (X := C.e i.succ) 1 p
    rw [he]
    exact lists_zero _ _ _
  | cons x L ih =>
    rw [factorProducts_cons] at h
    refine lists_mono subset_rfl (Nat.add_comm 1 L.length).le le_rfl
      (product_rule (jets_smooth (entries_smooth hB x.1) x.2) (factorProducts_smooth hB L) h i
        (fun u hu v hv => Listed.of_mem ⟨_,.head x L,?_⟩) fun u hu v hv => ?_)
    · rw [factorProducts_cons]
      exact ⟨_,jet_derive hu i,v,hv,rfl⟩
    · have h' := lists_mul (Listed.of_mem (mem_singleton u)) (ih hv)
      rw [one_mul,one_mul] at h'
      refine lists_mono ?_ le_rfl le_rfl h'
      rintro _ ⟨_,rfl,w,⟨L',hL,hw⟩,rfl⟩
      refine ⟨x :: L',.tail x hL,?_⟩
      rw [factorProducts_cons]
      exact ⟨_,hu,w,hw,rfl⟩

/-- A derivative of a higher product. -/
theorem higher_derive (h : F ∈ higherProducts C B m) (i : Fin 3) :
    (fun p => C.d F p i) ∈ lists (higherProducts C B (m + 1)) (m + 3) 1 := by
  obtain ⟨L,hL,h⟩ := mem_higher_iff.mp h
  refine lists_mono ?_ hL.length_le le_rfl (factor_derive hB i L h)
  rintro f ⟨L',h',hf⟩
  exact mem_higher_iff.mpr ⟨L',h'.admissible hL,hf⟩

/-- A derivative of a quadratic product (T). -/
theorem quadratic_derive (h : F ∈ quadraticProducts C B m) (i : Fin 3) :
    (fun p => C.d F p i) ∈ lists (quadraticProducts C B (m + 1)) 2 1 := by
  have he := entries_smooth (C := C) hB
  have ha : ∀ f ∈ C.family .accel, SmoothScalar I f := (C.isFamily _).smooth
  have hTa : ∀ f ∈ C.TSet (C.family .accel), SmoothScalar I f :=
    fun f hf => he .TA₀ f (T_accel_subset C hf)
  have h₁ : ∀ f ∈ C.dSet (C.TSet (triple B)) ∪ C.TSet (C.family .space) ∪
      C.dSet (C.family .time) ∪ curvature C, SmoothScalar I f :=
    union_smooth (union_smooth (union_smooth (gradient_smooth (he .TB)) (he .TA))
      (gradient_smooth (he .A₀))) (he .R)
  have h₂ : ∀ f ∈ C.family .space ∪ C.family .time ∪ C.dSet (triple B) ∪ C.TSet (triple B),
      SmoothScalar I f :=
    union_smooth (union_smooth (union_smooth (he .A) (he .A₀)) (gradient_smooth (he .B))) (he .TB)
  rcases h with ⟨r,s,hr,((h | h) | h) | h⟩ | ⟨r,s,hr,h⟩
  · exact jets_mul_derive (he .A₀) h₁
      (fun f hf => .inl ⟨r + 1,s,by omega,.inl (.inl (.inl hf))⟩)
      (fun f hf => .inl ⟨r,s + 1,by omega,.inl (.inl (.inl hf))⟩) h i
  · exact jets_mul_derive ha (he .TTB)
      (fun f hf => .inl ⟨r + 1,s,by omega,.inl (.inl (.inr hf))⟩)
      (fun f hf => .inl ⟨r,s + 1,by omega,.inl (.inl (.inr hf))⟩) h i
  · exact jets_mul_derive h₂ (he .TA₀)
      (fun f hf => .inl ⟨r + 1,s,by omega,.inl (.inr hf)⟩)
      (fun f hf => .inl ⟨r,s + 1,by omega,.inl (.inr hf)⟩) h i
  · exact jets_mul_derive (he .A) (he .A₀)
      (fun f hf => .inl ⟨r + 1,s,by omega,.inr hf⟩)
      (fun f hf => .inl ⟨r,s + 1,by omega,.inr hf⟩) h i
  · exact jets_mul_derive hTa (he .TA)
      (fun f hf => .inr ⟨r + 1,s,by omega,hf⟩) (fun f hf => .inr ⟨r,s + 1,by omega,hf⟩) h i

/-- A derivative of a generator (T) is a sum of generators (T) of the next order. -/
theorem product_derive (h : F ∈ productTerms C B m) (i : Fin 3) :
    (fun p => C.d F p i) ∈ lists (productTerms C B (m + 1)) (m + 3) 1 := by
  rcases h with h | h
  · exact lists_mono subset_union_left (by omega) le_rfl (quadratic_derive hB h i)
  · exact lists_mono subset_union_right le_rfl le_rfl (higher_derive hB h i)

/-! ### Words -/

/-- A word of length `j` maps the lists over (T) of the order `m` to lists of the order `m+j`. -/
theorem product_word {N : ℕ} {b : ℝ} (W : List (Fin 3)) (h : F ∈ lists (productTerms C B m) N b) :
    dW C W F ∈ lists (productTerms C B (m + W.length)) ((m + W.length + 3) ^ W.length * N) b := by
  induction W with
  | nil => exact lists_mono subset_rfl (by simp) le_rfl h
  | cons i W ih =>
    have h' := Listed.bind (T := productTerms C B (m + W.length + 1)) (K := m + W.length + 3)
      (β := 1) (φ := D I (C.e i.succ)) (fun _ c _ hu =>
        action_sum c fun k => productTerms_smooth hB _ _ (hu k)) ih zero_le_one
      fun u hu => product_derive hB hu i
    refine lists_mono subset_rfl ?_ (mul_one b).le h'
    calc (m + W.length + 3) ^ W.length * N * (m + W.length + 3)
        = (m + W.length + 3) ^ (W.length + 1) * N := by ring
      _ ≤ (m + (i :: W).length + 3) ^ (i :: W).length * N :=
        Nat.mul_le_mul_right N (Nat.pow_le_pow_left (by simp) _)

omit hB in
/-- A word acts on a real combination term by term. -/
theorem word_combination (W : List (Fin 3)) {q : ℕ} (c : Fin q → ℝ) {u : Fin q → M → ℝ}
    (hu : ∀ h, SmoothScalar I (u h)) :
    dW C W (∑ h, c h • u h) = ∑ h, c h • dW C W (u h) := by
  have he (v : Fin q → M → ℝ) : ∑ h, c h • v h = fun p => ∑ h, c h * v h p :=
    funext fun p => Finset.sum_apply p Finset.univ fun h => c h • v h
  rw [he,he]
  funext p
  rw [dW_sum C W Finset.univ (fun h => (SmoothScalar.constant (c h)).mul (hu h)) p]
  exact Finset.sum_congr rfl fun h _ => dW_const_mul C W (c h) (hu h) p

/-- The number of terms of a word on one generator. The coefficients have modulus at most one. -/
def generatorCount (m : ℕ) : ℕ := (m + 3) ^ m + principalCount m

/-- A word on a list over the contracted products and the products (T). -/
theorem contracted_product_word {n N : ℕ} {b : ℝ} (W : List (Fin 3)) (hW : n + W.length = m)
    (h : F ∈ lists (contracted C B n ∪ productTerms C B n) N b) :
    dW C W F ∈ lists (contracted C B m ∪ productTerms C B m) (N * generatorCount m) b := by
  have hs : ∀ f ∈ contracted C B n ∪ productTerms C B n, SmoothScalar I f :=
    union_smooth (fun f hf => contractions_smooth hB n f (.inl hf)) (productTerms_smooth hB n)
  refine lists_mono subset_rfl le_rfl (mul_one b).le (Listed.bind (φ := dW C W)
    (fun _ c _ hu => word_combination W c fun k => hs _ (hu k)) h zero_le_one fun u hu => ?_)
  rcases hu with ⟨V,U,α,β,hn,y,hy,rfl⟩ | hu
  · exact lists_mono (union_subset_union_right _ subset_union_right) (Nat.le_add_left _ _) le_rfl
      (contracted_word hB W V U α β (by omega) hy)
  · subst hW
    refine lists_mono subset_union_right ?_ le_rfl (product_word hB W (Listed.of_mem hu))
    rw [mul_one]
    exact (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)

/-- Words of length `m-1` on a list over the generators (Q) and (T) of the order one. -/
theorem first_order_word {N : ℕ} {b : ℝ} (W : List (Fin 3)) (hW : W.length + 1 = m)
    (h : F ∈ lists (contractions C B 1 ∪ productTerms C B 1) N b) :
    dW C W F ∈ lists (contractions C B m ∪ productTerms C B m) (N * generatorCount m) b := by
  have hs : ∀ f ∈ contractions C B 1 ∪ productTerms C B 1, SmoothScalar I f :=
    union_smooth (contractions_smooth hB 1) (productTerms_smooth hB 1)
  refine lists_mono subset_rfl le_rfl (mul_one b).le (Listed.bind (φ := dW C W)
    (fun _ c _ hu => word_combination W c fun k => hs _ (hu k)) h zero_le_one fun u hu => ?_)
  rcases hu with (hu | ⟨V,U,i,j,hn,x,hx,y,hy,rfl⟩) | hu
  · have h' := contracted_product_word (m := m) (n := 1) (N := 1) (b := 1) hB W (by omega)
      (Listed.of_mem (.inl hu))
    rw [one_mul] at h'
    exact lists_mono (union_subset_union_left _ subset_union_left) le_rfl le_rfl h'
  · obtain rfl := List.eq_nil_of_length_eq_zero (show V.length = 0 by omega)
    obtain rfl := List.eq_nil_of_length_eq_zero (show U.length = 0 by omega)
    exact lists_mono (union_subset_union subset_union_right subset_union_right)
      (Nat.le_add_left _ _) le_rfl (skew_word hB W i j hW hx hy)
  · have h' := contracted_product_word (m := m) (n := 1) (N := 1) (b := 1) hB W (by omega)
      (Listed.of_mem (.inr hu))
    rw [one_mul] at h'
    exact lists_mono (union_subset_union_left _ subset_union_left) le_rfl le_rfl h'

end Derive

end Setting

end Curvature.Recovery.ForcingClasses
