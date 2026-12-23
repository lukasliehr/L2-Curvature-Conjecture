import Curvature.Connection.Words.Leaf

/-!
# Universal expansion of iterated frame derivatives

For Lemma `st:a25-cap-data:conversion`. The components of iterated covariant derivatives in a frame
satisfy the recursion

`X_{n+1}(l,K) = d_l X_n(K) - ∑_j ∑_a r_l^a_{K j} X_n(K[j ↦ a])`.

Its solution is the leading word on the components of the tensor plus a finite combination of the
products `(∏ d^{p_α} r) d^h [W]`. The coefficients are found by a recursion on formal products.
Thus they are fixed before the frame, the rotations and the tensor.
-/

open Module Set
noncomputable section

namespace Curvature.Recovery.Conversion

open Connection.Words (Entry word word_nil word_cons)
open Function (update)

variable {b n : ℕ}

/-- The formal product `(∏_α d^{p_α} r) d^h [W]` for a tensor of rank `b`. Each rotation factor has
its word and the index `(l,a,i)` of the entry `r_l^a_i`. The word on the tensor component comes
last. -/
structure Product (b : ℕ) where
  /-- The rotation entries with their ordered derivatives. -/
  rotations : List (List (Fin 3) × Entry)
  /-- The ordered derivatives of the tensor component. -/
  word : List (Fin 3)
  /-- The indices of the tensor component. -/
  slots : Fin b → Fin 3

namespace Product

/-- The total order `h + ∑_α (p_α + 1)`. -/
def order (t : Product b) : ℕ :=
  t.word.length + (t.rotations.map fun q => q.1.length + 1).sum

/-- One more rotation factor. -/
def cons (q : List (Fin 3) × Entry) (t : Product b) : Product b :=
  ⟨q :: t.rotations,t.word,t.slots⟩

theorem order_cons (q : List (Fin 3) × Entry) (t : Product b) :
    (cons q t).order = t.order + (q.1.length + 1) := by
  simp only [order,cons,List.map_cons,List.sum_cons]
  omega

/-- The formal derivative `d_i` of a product. -/
def rise (i : Fin 3) (S : List (Fin 3)) (v : Fin b → Fin 3) :
    List (List (Fin 3) × Entry) → Product b →₀ ℝ
  | [] => .single ⟨[],i :: S,v⟩ 1
  | q :: R => .single ⟨(i :: q.1,q.2) :: R,S,v⟩ 1 + (rise i S v R).mapDomain (cons q)

theorem rise_order (i : Fin 3) (S : List (Fin 3)) (v : Fin b → Fin 3)
    (R : List (List (Fin 3) × Entry)) : ∀ t ∈ (rise i S v R).support,
      t.order = (⟨R,S,v⟩ : Product b).order + 1 ∧ (R ≠ [] → t.rotations ≠ []) := by
  classical
  induction R with
  | nil =>
    intro t ht
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset ht)
    exact ⟨by simp [order],fun h => absurd rfl h⟩
  | cons q R ih =>
    intro t ht
    rcases Finset.mem_union.mp (Finsupp.support_add ht) with h | h
    · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
      refine ⟨?_,fun _ => List.cons_ne_nil _ _⟩
      simp only [order,List.map_cons,List.sum_cons,List.length_cons]
      omega
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
      refine ⟨?_,fun _ => List.cons_ne_nil _ _⟩
      have h₁ := order_cons q (⟨R,S,v⟩ : Product b)
      rw [cons] at h₁
      rw [order_cons,(ih s hs).1,h₁]
      omega

/-- The formal derivative of a combination of products. -/
def raise (i : Fin 3) : (Product b →₀ ℝ) →ₗ[ℝ] Product b →₀ ℝ :=
  Finsupp.linearCombination ℝ fun t => rise i t.word t.slots t.rotations

/-- The product of a combination with one rotation factor. -/
def multiply (q : List (Fin 3) × Entry) : (Product b →₀ ℝ) →ₗ[ℝ] Product b →₀ ℝ :=
  Finsupp.lmapDomain ℝ ℝ (cons q)

/-- The combinations of products of order `n`. -/
def full (b n : ℕ) : Submodule ℝ (Product b →₀ ℝ) :=
  Finsupp.supported ℝ ℝ {t | t.order = n}

/-- The combinations of products of order `n` with at least one rotation. -/
def proper (b n : ℕ) : Submodule ℝ (Product b →₀ ℝ) :=
  Finsupp.supported ℝ ℝ {t | t.order = n ∧ t.rotations ≠ []}

theorem proper_le : proper b n ≤ full b n := Finsupp.supported_mono fun _ h => h.1

theorem raise_mem (i : Fin 3) {c : Product b →₀ ℝ} (hc : c ∈ proper b n) :
    raise i c ∈ proper b (n+1) := by
  rw [raise,Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
  have h : t.order = n ∧ t.rotations ≠ [] := (Finsupp.mem_supported ℝ c).mp hc ht
  refine (Finsupp.mem_supported ℝ _).mpr fun s hs => ?_
  have h' := rise_order i t.word t.slots t.rotations s hs
  exact ⟨h'.1.trans (congrArg (· + 1) h.1),h'.2 h.2⟩

theorem multiply_mem (a : Entry) {c : Product b →₀ ℝ} (hc : c ∈ full b n) :
    multiply ([],a) c ∈ proper b (n+1) := by
  classical
  refine (Finsupp.mem_supported ℝ _).mpr fun t ht => ?_
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ht)
  have h : s.order = n := (Finsupp.mem_supported ℝ c).mp hc hs
  exact ⟨(order_cons _ _).trans (congrArg (· + 1) h),List.cons_ne_nil _ _⟩

/-! ### Values -/

variable {B : Type*} [CommRing B] [Algebra ℝ B] (δ : Fin 3 → Derivation ℝ B B) (r : Entry → B)
  (u : (Fin b → Fin 3) → B)

/-- The value of a formal product in an algebra with three derivations. -/
def value (t : Product b) : B :=
  (t.rotations.map fun q => Connection.Words.word δ q.1 (r q.2)).prod *
    Connection.Words.word δ t.word (u t.slots)

theorem value_cons (q : List (Fin 3) × Entry) (t : Product b) :
    value δ r u (cons q t) = Connection.Words.word δ q.1 (r q.2) * value δ r u t := by
  rw [value,cons,List.map_cons,List.prod_cons,mul_assoc]
  rfl

/-- The value of a combination of products. -/
def combine : (Product b →₀ ℝ) →ₗ[ℝ] B := Finsupp.linearCombination ℝ (value δ r u)

theorem combine_single (t : Product b) : combine δ r u (.single t 1) = value δ r u t := by
  rw [combine,Finsupp.linearCombination_single,one_smul]

theorem combine_multiply (q : List (Fin 3) × Entry) (c : Product b →₀ ℝ) :
    combine δ r u (multiply q c) = Connection.Words.word δ q.1 (r q.2) * combine δ r u c := by
  rw [multiply,Finsupp.lmapDomain_apply,combine,Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by
    rw [Function.comp_apply,value_cons,mul_smul_comm]

theorem derive_value (i : Fin 3) (S : List (Fin 3)) (v : Fin b → Fin 3)
    (R : List (List (Fin 3) × Entry)) :
    δ i (value δ r u ⟨R,S,v⟩) = combine δ r u (rise i S v R) := by
  induction R with
  | nil =>
    rw [rise,combine_single]
    simp only [value,List.map_nil,List.prod_nil,one_mul,word_cons]
  | cons q R ih =>
    have h := value_cons δ r u q ⟨R,S,v⟩
    have h' := value_cons δ r u (i :: q.1,q.2) ⟨R,S,v⟩
    rw [cons] at h h'
    rw [h,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ih,rise,map_add,combine_single,h',
      word_cons,← Finsupp.lmapDomain_apply ℝ ℝ,← multiply,combine_multiply]
    ring

theorem derive_combine (i : Fin 3) (c : Product b →₀ ℝ) :
    δ i (combine δ r u c) = combine δ r u (raise i c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c c' h h' => rw [map_add,map_add,h,h',map_add,map_add]
  | single t a =>
    rw [raise,Finsupp.linearCombination_single,map_smul,combine,
      Finsupp.linearCombination_single,Derivation.map_smul,derive_value]
    rfl

end Product

open Product

/-! ### The recursion -/

/-- The leading product. The new derivative slots come first. -/
def lead : (n : ℕ) → (Fin (b+n) → Fin 3) → Product b
  | 0, K => ⟨[],[],K⟩
  | n+1, K => ⟨[],K 0 :: (lead n (Fin.tail K)).word,(lead n (Fin.tail K)).slots⟩

/-- The combination of all other products. -/
def correction : (n : ℕ) → (Fin (b+n) → Fin 3) → Product b →₀ ℝ
  | 0, _ => 0
  | n+1, K => raise (K 0) (correction n (Fin.tail K)) -
      ∑ j, ∑ a, multiply ([],K 0,a,(Fin.tail K : Fin (b+n) → Fin 3) j)
        (.single (lead n (update (Fin.tail K) j a)) 1 + correction n (update (Fin.tail K) j a))

theorem lead_rotations (K : Fin (b+n) → Fin 3) : (lead n K).rotations = [] := by
  cases n <;> rfl

theorem lead_order (K : Fin (b+n) → Fin 3) : (lead n K).order = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (Fin.tail K)
    rw [Product.order,lead_rotations] at h ⊢
    exact congrArg (· + 1) h

theorem correction_mem (K : Fin (b+n) → Fin 3) : correction n K ∈ proper b n := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    refine Submodule.sub_mem _ (raise_mem _ (ih _)) (Submodule.sum_mem _ fun j _ =>
      Submodule.sum_mem _ fun a _ => multiply_mem _ (Submodule.add_mem _ ?_ (proper_le (ih _))))
    exact Finsupp.single_mem_supported ℝ _ (lead_order _)

section Values

variable {B : Type*} [CommRing B] [Algebra ℝ B] (δ : Fin 3 → Derivation ℝ B B) (r : Entry → B)
  (u : (Fin b → Fin 3) → B)

/-- The solution of the recursion for the components of iterated derivatives. -/
theorem recursion_eq {X : ∀ n, (Fin (b+n) → Fin 3) → B} (h₀ : ∀ K, X 0 K = u K)
    (hs : ∀ n K, X (n+1) K = δ (K 0) (X n (Fin.tail K)) -
      ∑ j, ∑ a, r (K 0,a,(Fin.tail K : Fin (b+n) → Fin 3) j) * X n (update (Fin.tail K) j a))
    (n : ℕ) (K : Fin (b+n) → Fin 3) :
    X n K = value δ r u (lead n K) + combine δ r u (correction n K) := by
  induction n with
  | zero =>
    rw [h₀,correction,map_zero,add_zero,lead,value]
    simp only [List.map_nil,List.prod_nil,one_mul,word_nil]
  | succ n ih =>
    rw [hs,ih,map_add,derive_combine,correction,map_sub,map_sum]
    have h : δ (K 0) (value δ r u (lead n (Fin.tail K))) = value δ r u (lead (n+1) K) := by
      rw [value,lead_rotations,lead,value]
      simp only [List.map_nil,List.prod_nil,one_mul,word_cons]
    rw [h,add_sub_assoc]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih,combine_multiply,map_add,combine_single,word_nil]

end Values

/-! ### Labels -/

/-- The label with the derivative slots `w` first and the tensor slots `v` after them. -/
def label (w : Fin n → Fin 3) (v : Fin b → Fin 3) : Fin (b+n) → Fin 3 :=
  Fin.append w v ∘ Fin.cast (Nat.add_comm b n)

theorem label_zero (w : Fin 0 → Fin 3) (v : Fin b → Fin 3) : label w v = v := by
  funext i
  have h : Fin.cast (Nat.add_comm b 0) i = Fin.natAdd 0 i := Fin.ext (by simp)
  rw [label,Function.comp_apply,h,Fin.append_right]

theorem label_succ (w : Fin (n+1) → Fin 3) (v : Fin b → Fin 3) :
    label w v = (Fin.cons (w 0) (label (Fin.tail w) v) : Fin (b+n+1) → Fin 3) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · have h : Fin.cast (Nat.add_comm b (n+1)) 0 = Fin.castAdd b (0 : Fin (n+1)) := rfl
    rw [label,Function.comp_apply,h,Fin.append_left,Fin.cons_zero]
  · rw [Fin.cons_succ,label,label,Function.comp_apply,Function.comp_apply]
    obtain ⟨i,hi⟩ := i
    by_cases h : i < n
    · have h₁ : Fin.cast (Nat.add_comm b (n+1)) (Fin.succ ⟨i,hi⟩) =
          Fin.castAdd b (Fin.succ ⟨i,h⟩) := rfl
      have h₂ : Fin.cast (Nat.add_comm b n) ⟨i,hi⟩ = Fin.castAdd b ⟨i,h⟩ := rfl
      rw [h₁,h₂,Fin.append_left,Fin.append_left]
      rfl
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
      have hm : m < b := by
        have h' : n + m < b + n := hi
        omega
      have h₁ : Fin.cast (Nat.add_comm b (n+1)) (Fin.succ ⟨n+m,hi⟩) =
          Fin.natAdd (n+1) ⟨m,hm⟩ := Fin.ext (by simp; omega)
      have h₂ : Fin.cast (Nat.add_comm b n) ⟨n+m,hi⟩ = Fin.natAdd n ⟨m,hm⟩ := rfl
      rw [h₁,h₂,Fin.append_right,Fin.append_right]

/-- Every label has exactly one such decomposition. -/
def labels (b n : ℕ) : (Fin n → Fin 3) × (Fin b → Fin 3) ≃ (Fin (b+n) → Fin 3) :=
  (Fin.appendEquiv n b).trans ((finCongr (Nat.add_comm n b)).arrowCongr (Equiv.refl _))

theorem labels_apply (w : Fin n → Fin 3) (v : Fin b → Fin 3) : labels b n (w,v) = label w v := rfl

/-- The leading word has the derivative indices in their order. -/
theorem lead_label (w : Fin n → Fin 3) (v : Fin b → Fin 3) :
    lead n (label w v) = ⟨[],List.ofFn w,v⟩ := by
  induction n with
  | zero => rw [label_zero,lead,List.ofFn_zero]
  | succ n ih =>
    rw [label_succ,lead,Fin.cons_zero,Fin.tail_cons,ih,List.ofFn_succ]
    rfl

end Curvature.Recovery.Conversion
