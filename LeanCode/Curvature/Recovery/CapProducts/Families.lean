import Curvature.Recovery.CapProducts.Budget
import Curvature.Recovery.Order.ProductLists
import Curvature.Recovery.WordLinear

/-!
# Products of the entries of differentiated arrays

Families of Definition `st:fd177-1:products` for the words of any three smooth vector fields, so
that the same definitions serve a slab and its caps. The entries of the words of length `p` of two
arrays `Φ` and `P` have the weights `p+1` and `p+2`. A product of such entries is described by the
types of its factors. A word applied to a product of `l` factors is distributed over the factors
by the ordered product rule `st:fm175-1:ordered-products`. It raises the weight by its length and
costs a factor `l^p` in the coefficient budget.
-/

open Module Set
open scoped ContDiff Manifold Pointwise Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Connection.Words (composite composite_append composite_smooth ordered_products part
  part_length)

section Frame

variable {E K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N] (J : ModelWithCorners ℝ E K)
  (e : Fin 3 → ∀ p : N, TangentSpace J p) {κ κ' : Type*}

/-- The array `d^p U` of all words of length `p`. -/
def frameJet (p : ℕ) (U : N → κ → ℝ) (x : N) (a : (Fin p → Fin 3) × κ) : ℝ :=
  composite J e (List.ofFn a.1) (fun y => U y a.2) x

/-- The family of the entries of `d^p U`. -/
def entries (p : ℕ) (U : N → κ → ℝ) : Set (N → ℝ) :=
  range fun (a : (Fin p → Fin 3) × κ) x => frameJet J e p U x a

/-- The type of a factor. The tag `source` is false for the first array and true for the second
one, and `order` is the length of the word. -/
structure Factor where
  source : Bool
  order : ℕ

/-- The weight is `p+1` for the first array and `p+2` for the second one. -/
def Factor.weight (y : Factor) : ℕ := y.order + 1 + y.source.toNat

/-- The family of a factor. -/
def Factor.family (Φ : N → κ → ℝ) (P : N → κ' → ℝ) (y : Factor) : Set (N → ℝ) :=
  if y.source then entries J e y.order P else entries J e y.order Φ

/-- The products of `l` entries with total weight `w`, at most `r` of which come from `P`. -/
def products (Φ : N → κ → ℝ) (P : N → κ' → ℝ) (l r w : ℕ) : Set (N → ℝ) :=
  {F | ∃ (y : Fin l → Factor) (u : Fin l → N → ℝ), (∀ a, u a ∈ (y a).family J e Φ P) ∧
    ∑ a, (y a).weight = w ∧ ∑ a, (y a).source.toNat ≤ r ∧ F = fun x => ∏ a, u a x}

variable {J e} {p l l' r r' w w' : ℕ} {U : N → κ → ℝ} {V : N → κ' → ℝ} {Φ : N → κ → ℝ}
  {P : N → κ' → ℝ} {F G : N → ℝ}

theorem mem_entries {f : N → ℝ} : f ∈ entries J e p U ↔
    ∃ (W : List (Fin 3)) (b : κ), W.length = p ∧ f = composite J e W fun x => U x b := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨List.ofFn a.1,a.2,List.length_ofFn,rfl⟩
  · rintro ⟨W,b,rfl,rfl⟩
    refine ⟨(W.get,b),?_⟩
    change composite J e (List.ofFn W.get) (fun x => U x b) = _
    rw [List.ofFn_get]

theorem word_mem (W : List (Fin 3)) (b : κ) :
    composite J e W (fun x => U x b) ∈ entries J e W.length U := mem_entries.mpr ⟨W,b,rfl,rfl⟩

theorem value_mem (b : κ) : (fun x => U x b) ∈ entries J e 0 U :=
  mem_entries.mpr ⟨[],b,rfl,rfl⟩

theorem entries_word {f : N → ℝ} (h : f ∈ entries J e p U) (W : List (Fin 3)) :
    composite J e W f ∈ entries J e (p + W.length) U := by
  obtain ⟨V,b,rfl,rfl⟩ := mem_entries.mp h
  exact mem_entries.mpr ⟨W ++ V,b,by rw [List.length_append,add_comm],
    (composite_append J e W V _).symm⟩

theorem entries_joined : entries J e p (joined U V) = entries J e p U ∪ entries J e p V := by
  ext f
  simp only [mem_union,mem_entries]
  constructor
  · rintro ⟨W,b | b,h,rfl⟩
    · exact .inl ⟨W,b,h,rfl⟩
    · exact .inr ⟨W,b,h,rfl⟩
  · rintro (⟨W,b,h,rfl⟩ | ⟨W,b,h,rfl⟩)
    · exact ⟨W,.inl b,h,rfl⟩
    · exact ⟨W,.inr b,h,rfl⟩

theorem entries_left : entries J e p U ⊆ entries J e p (joined U V) := by
  rw [entries_joined]
  exact subset_union_left

theorem entries_right : entries J e p V ⊆ entries J e p (joined U V) := by
  rw [entries_joined]
  exact subset_union_right

/-! ### Products -/

theorem Factor.one_le_weight (y : Factor) : 1 ≤ y.weight := by
  rw [Factor.weight]
  omega

theorem products_first (h : F ∈ entries J e p Φ) : F ∈ products J e Φ P 1 0 (p + 1) := by
  refine ⟨fun _ => ⟨false,p⟩,fun _ => F,fun _ => ?_,?_,?_,?_⟩
  · simpa [Factor.family] using h
  · simp [Factor.weight]
  · simp
  · simp

theorem products_second (h : F ∈ entries J e p P) : F ∈ products J e Φ P 1 1 (p + 2) := by
  refine ⟨fun _ => ⟨true,p⟩,fun _ => F,fun _ => ?_,?_,?_,?_⟩
  · simpa [Factor.family] using h
  · simp [Factor.weight]
  · simp
  · simp

theorem products_mono (h : F ∈ products J e Φ P l r w) (hr : r ≤ r') :
    F ∈ products J e Φ P l r' w := by
  obtain ⟨y,u,hu,hw,hs,hF⟩ := h
  exact ⟨y,u,hu,hw,hs.trans hr,hF⟩

theorem products_mul (h : F ∈ products J e Φ P l r w) (h' : G ∈ products J e Φ P l' r' w') :
    F * G ∈ products J e Φ P (l + l') (r + r') (w + w') := by
  obtain ⟨y,u,hu,hw,hs,rfl⟩ := h
  obtain ⟨y',u',hu',hw',hs',rfl⟩ := h'
  refine ⟨Fin.append y y',Fin.append u u',fun a => ?_,?_,?_,?_⟩
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · rw [Fin.append_left,Fin.append_left]
      exact hu a
    · rw [Fin.append_right,Fin.append_right]
      exact hu' a
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,hw,hw']
  · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right]
    exact Nat.add_le_add hs hs'
  · funext x
    simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,Pi.mul_apply]

theorem products_mul_subset : products J e Φ P l r w * products J e Φ P l' r' w' ⊆
    products J e Φ P (l + l') (r + r') (w + w') := by
  rintro _ ⟨F,hF,G,hG,rfl⟩
  exact products_mul hF hG

/-- The number of factors is at most the weight. -/
theorem products_length (h : F ∈ products J e Φ P l r w) : l ≤ w := by
  obtain ⟨y,u,-,hw,-,-⟩ := h
  calc l = ∑ _a : Fin l, 1 := by simp
    _ ≤ ∑ a, (y a).weight := Finset.sum_le_sum fun a _ => (y a).one_le_weight
    _ = w := hw

/-! ### Derivatives -/

theorem family_word {y : Factor} {f : N → ℝ} (h : f ∈ y.family J e Φ P) (W : List (Fin 3)) :
    composite J e W f ∈ (⟨y.source,y.order + W.length⟩ : Factor).family J e Φ P := by
  obtain ⟨c,q⟩ := y
  cases c
  · simp only [Factor.family,Bool.false_eq_true,if_false] at h ⊢
    exact entries_word h W
  · simp only [Factor.family,if_true] at h ⊢
    exact entries_word h W

variable [IsManifold J ∞ N] (he : ∀ i, SmoothField J (e i))
include he

theorem entries_smooth (hU : ∀ b, SmoothScalar J fun x => U x b) :
    ∀ f ∈ entries J e p U, SmoothScalar J f := by
  rintro _ ⟨a,rfl⟩
  exact composite_smooth he _ (hU a.2)

theorem family_smooth (hΦ : ∀ b, SmoothScalar J fun x => Φ x b)
    (hP : ∀ b, SmoothScalar J fun x => P x b) (y : Factor) :
    ∀ f ∈ y.family J e Φ P, SmoothScalar J f := by
  rw [Factor.family]
  split_ifs
  · exact entries_smooth he hP
  · exact entries_smooth he hΦ

omit [IsManifold J ∞ N] he in
theorem prod_smooth {ι : Type*} (s : Finset ι) {u : ι → N → ℝ}
    (hu : ∀ a, SmoothScalar J (u a)) : SmoothScalar J fun x => ∏ a ∈ s, u a x := by
  have h := (Connection.smoothAlgebra J N).prod_mem (t := s) (f := u) fun a _ => hu a
  have h' : ∏ a ∈ s, u a = fun x => ∏ a ∈ s, u a x := funext fun x => Finset.prod_apply x s u
  rw [h'] at h
  exact h

theorem products_smooth (hΦ : ∀ b, SmoothScalar J fun x => Φ x b)
    (hP : ∀ b, SmoothScalar J fun x => P x b) :
    ∀ F ∈ products J e Φ P l r w, SmoothScalar J F := by
  rintro _ ⟨y,u,hu,-,-,rfl⟩
  exact prod_smooth _ fun a => family_smooth he hΦ hP _ _ (hu a)

/-- A word applied to a product of `l` factors. -/
theorem products_word (hΦ : ∀ b, SmoothScalar J fun x => Φ x b)
    (hP : ∀ b, SmoothScalar J fun x => P x b) (h : F ∈ products J e Φ P l r w)
    (W : List (Fin 3)) :
    Combo (products J e Φ P l r (w + W.length)) (l ^ W.length) (composite J e W F) := by
  obtain ⟨y,u,hu,hw,hs,rfl⟩ := h
  have hd : composite J e W (fun x => ∏ a, u a x) =
      ∑ σ : Fin W.length → Fin l, (1:ℝ) • fun x => ∏ a, composite J e (part W σ a) (u a) x := by
    funext x
    rw [ordered_products he W u (fun a => family_smooth he hΦ hP _ _ (hu a)) x,Finset.sum_apply]
    exact Finset.sum_congr rfl fun σ _ => (one_mul _).symm
  rw [hd]
  refine .of_fintype _ _ (fun σ => ?_) (by simp)
  refine ⟨fun a => ⟨(y a).source,(y a).order + (part W σ a).length⟩,_,
    fun a => family_word (hu a) _,?_,hs,rfl⟩
  have hl := part_length W σ
  rw [← hw,← hl,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Factor.weight]
  omega

omit he in
/-- Words are linear on combinations of smooth functions. -/
theorem composite_linear (he : ∀ i, SmoothField J (e i)) (W : List (Fin 3)) {S : Set (N → ℝ)}
    (hS : ∀ u ∈ S, SmoothScalar J u) (n : ℕ) (c : Fin n → ℝ) (u : Fin n → N → ℝ)
    (hu : ∀ h, u h ∈ S) :
    composite J e W (∑ h, c h • u h) = ∑ h, c h • composite J e W (u h) := by
  have hs (h : Fin n) : SmoothScalar J fun x => c h * u h x :=
    (SmoothScalar.constant (c h)).mul (hS _ (hu h))
  have hf : (∑ h, c h • u h) = fun x => ∑ h, c h * u h x := funext fun x => by
    rw [Finset.sum_apply]
    rfl
  funext x
  rw [hf,composite_sum he W Finset.univ hs x,Finset.sum_apply]
  exact Finset.sum_congr rfl fun h _ => composite_const_mul he W (c h) (hS _ (hu h)) x

/-- A word applied to a combination. -/
theorem Combo.word {S T : Set (N → ℝ)} {k k' : ℝ} (h : Combo S k F)
    (hS : ∀ u ∈ S, SmoothScalar J u) (W : List (Fin 3)) (hk' : 0 ≤ k')
    (hT : ∀ u ∈ S, Combo T k' (composite J e W u)) : Combo T (k * k') (composite J e W F) :=
  h.bind (composite_linear he W hS) hk' hT

/-- All words of length `p` applied to a represented array. The `3^p` words multiply the budget. -/
theorem Represented.jets [Fintype κ] {S T : Set (N → ℝ)} {k k' : ℝ} (h : Represented S k U)
    (hS : ∀ u ∈ S, SmoothScalar J u) (p : ℕ) (hk' : 0 ≤ k')
    (hT : ∀ u ∈ S, ∀ W : List (Fin 3), W.length = p → Combo T k' (composite J e W u)) :
    Represented T (3 ^ p * k' * k) (frameJet J e p U) := by
  obtain ⟨a,hG,hN⟩ := represented_iff.mp h
  refine represented_iff.mpr ⟨fun b => a b.2 * k',fun b => (hG b.2).word he hS _ hk' fun u hu =>
    hT u hu _ List.length_ofFn,?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_mul]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  calc 3 ^ p * (∑ b, a b) * k' = 3 ^ p * k' * ∑ b, a b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (mul_nonneg (by positivity) hk')

end Frame

end Curvature.Recovery.CapProducts
