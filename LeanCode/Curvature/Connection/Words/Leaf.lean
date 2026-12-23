import Curvature.Connection.Words.Products

/-!
# The commutator of the leaf Laplacian with a word

The algebra behind Lemma `st:remainder-flux:commutator`. Three derivations with the rotation
entries `r_l^p_m` and the frame bracket determine `Δ = e_l e_l - β_l e_l` and all its commutators
with words. Products of rotation entries and derivatives of a function are recorded by formal
terms. The product of all such algebras is again one. Hence one finite list of real coefficients
represents the commutator for every frame and every function.
-/

open scoped ContDiff
noncomputable section

namespace Curvature.Connection.Words

universe u

/-- The relations of an orthonormal frame on a leaf. The entry `r l p m` is `(A_l)^p_m`. -/
structure LeafAlgebra (B : Type*) [CommRing B] [Algebra ℝ B] where
  e : Fin 3 → Derivation ℝ B B
  r : Fin 3 → Fin 3 → Fin 3 → B
  bracket (l m : Fin 3) (f : B) :
    e l (e m f) - e m (e l f) = ∑ p, (r l p m - r m p l) * e p f

/-- Indices `(l,p,m)` of the rotation entries. -/
abbrev Entry := Fin 3 × Fin 3 × Fin 3

/-- The formal products `d_R r · d_S f` and `d_{R₁} r · d_{R₂} r · d_S f`. -/
inductive Term
  | one (R : List (Fin 3)) (a : Entry) (S : List (Fin 3))
  | two (R₁ : List (Fin 3)) (a : Entry) (R₂ : List (Fin 3)) (b : Entry) (S : List (Fin 3))

namespace Term

/-- The orders that occur for a word of length `j`, namely `d^{r+1}A d^{s+1}f` and `d^rA d^{s+2}f`
with `r + s = j - 1`, and `d^{r₁}A d^{r₂}A d^{s+1}f` with `r₁ + r₂ + s = j - 1`. -/
def Orders (j : ℕ) : Term → Prop
  | one R _ S => ∃ r s, r + s + 1 = j ∧
      (R.length = r+1 ∧ S.length = s+1 ∨ R.length = r ∧ S.length = s+2)
  | two R₁ _ R₂ _ S => ∃ r₁ r₂ s, r₁ + r₂ + s + 1 = j ∧
      R₁.length = r₁ ∧ R₂.length = r₂ ∧ S.length = s+1

variable {j : ℕ} {R R₁ R₂ S : List (Fin 3)} {a b : Entry}

theorem orders_one : (one R a S).Orders j ↔
    1 ≤ j ∧ 1 ≤ S.length ∧ R.length + S.length = j+1 := by
  constructor
  · rintro ⟨r,s,h,h' | h'⟩ <;> omega
  · rintro ⟨h₁,h₂,h₃⟩
    rcases Nat.eq_zero_or_pos R.length with h | h
    · exact ⟨0,S.length-2,by omega,.inr ⟨h,by omega⟩⟩
    · exact ⟨R.length-1,S.length-1,by omega,.inl ⟨by omega,by omega⟩⟩

theorem orders_two : (two R₁ a R₂ b S).Orders j ↔
    1 ≤ S.length ∧ R₁.length + R₂.length + S.length = j := by
  constructor
  · rintro ⟨r₁,r₂,s,h,h'⟩
    omega
  · rintro ⟨h₁,h₂⟩
    exact ⟨_,_,S.length-1,by omega,rfl,rfl,by omega⟩

/-- For one derivative the products are `dA df`, `A d²f` and `A A df`. -/
theorem orders_single {t : Term} : t.Orders 1 ↔ (∃ i a k, t = one [i] a [k]) ∨
    (∃ a i k, t = one [] a [i,k]) ∨ ∃ a b k, t = two [] a [] b [k] := by
  constructor
  · cases t with
    | one R a S =>
      rintro ⟨r,s,h,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩
      · obtain rfl : r = 0 := by omega
        obtain rfl : s = 0 := by omega
        obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp h₁
        obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp h₂
        exact .inl ⟨i,a,k,rfl⟩
      · obtain rfl : r = 0 := by omega
        obtain rfl : s = 0 := by omega
        obtain ⟨i,k,rfl⟩ := List.length_eq_two.mp h₂
        obtain rfl := List.length_eq_zero_iff.mp h₁
        exact .inr (.inl ⟨a,i,k,rfl⟩)
    | two R₁ a R₂ b S =>
      rintro ⟨r₁,r₂,s,h,h₁,h₂,h₃⟩
      obtain rfl := List.length_eq_zero_iff.mp (show R₁.length = 0 by omega)
      obtain rfl := List.length_eq_zero_iff.mp (show R₂.length = 0 by omega)
      obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp (show S.length = 1 by omega)
      exact .inr (.inr ⟨a,b,k,rfl⟩)
  · rintro (⟨i,a,k,rfl⟩ | ⟨a,i,k,rfl⟩ | ⟨a,b,k,rfl⟩)
    · exact orders_one.mpr (by simp)
    · exact orders_one.mpr (by simp)
    · exact orders_two.mpr (by simp)

end Term

namespace LeafAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : LeafAlgebra B)

/-- The bracket coefficient `c^p_{lm} = r_l^p_m - r_m^p_l`. -/
def c (l m p : Fin 3) : B := E.r l p m - E.r m p l

/-- The trace `β_l = ∑ r_i^l_i`. -/
def β (l : Fin 3) : B := ∑ i, E.r i l i

/-- The leaf Laplacian `Δf = e_l e_l f - β_l e_l f`. -/
def lap (f : B) : B := ∑ l, (E.e l (E.e l f) - E.β l * E.e l f)

theorem exchange (l m : Fin 3) (f : B) :
    E.e l (E.e m f) = E.e m (E.e l f) + ∑ p, E.c l m p * E.e p f :=
  eq_add_of_sub_eq' (E.bracket l m f)

/-- The commutator of the Laplacian with one frame derivative. -/
theorem lap_commutator (m : Fin 3) (f : B) : E.lap (E.e m f) - E.e m (E.lap f) =
    ∑ l, ∑ p, (E.e l (E.c l m p) * E.e p f +
      E.c l m p * (E.e l (E.e p f) + E.e p (E.e l f))) +
    ∑ l, E.e m (E.β l) * E.e l f + ∑ l, ∑ p, E.β l * E.c m l p * E.e p f := by
  have h₁ (l : Fin 3) : E.e l (E.e l (E.e m f)) = E.e m (E.e l (E.e l f)) +
      ∑ p, E.c l m p * E.e p (E.e l f) +
        ∑ p, (E.e l (E.c l m p) * E.e p f + E.c l m p * E.e l (E.e p f)) := by
    rw [E.exchange l m f,map_add,map_sum,E.exchange l m (E.e l f)]
    simp only [der_mul]
  have h₂ (l : Fin 3) : E.e m (E.β l * E.e l f) = E.e m (E.β l) * E.e l f +
      (E.β l * E.e l (E.e m f) + ∑ p, E.β l * E.c m l p * E.e p f) := by
    rw [der_mul,E.exchange m l f,mul_add,Finset.mul_sum]
    simp only [mul_assoc]
  simp only [lap,map_sum,map_sub]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h₁,h₂]
  simp only [mul_add,Finset.sum_add_distrib]
  abel

/-- A rotation entry with its index. -/
def entry (a : Entry) : B := E.r a.1 a.2.1 a.2.2

/-- The value of a formal product for the function `f`. -/
def value (f : B) : Term → B
  | .one R a S => word E.e R (E.entry a) * word E.e S f
  | .two R₁ a R₂ b S => word E.e R₁ (E.entry a) * word E.e R₂ (E.entry b) * word E.e S f

/-- The real span of the products with the orders for words of length `j`. -/
def cls (f : B) (j : ℕ) : Submodule ℝ B := Submodule.span ℝ (E.value f '' {t | t.Orders j})

variable {E} {f x : B} {j : ℕ}

theorem value_mem {t : Term} (ht : t.Orders j) : E.value f t ∈ E.cls f j :=
  Submodule.subset_span ⟨t,ht,rfl⟩

/-- A frame derivative raises the total order by one. -/
theorem derive_mem (i : Fin 3) (hx : x ∈ E.cls f j) : E.e i x ∈ E.cls f (j+1) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t,ht,rfl⟩ := hy
    cases t with
    | one R a S =>
      obtain ⟨h₁,h₂,h₃⟩ := (Term.orders_one (a := a)).mp ht
      rw [value,der_mul]
      exact Submodule.add_mem _
        (value_mem (t := .one (i :: R) a S) (Term.orders_one.mpr (by simp; omega)))
        (value_mem (t := .one R a (i :: S)) (Term.orders_one.mpr (by simp; omega)))
    | two R₁ a R₂ b S =>
      obtain ⟨h₁,h₂⟩ := (Term.orders_two (a := a) (b := b)).mp ht
      rw [value,der_mul,der_mul,add_mul]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (value_mem (t := .two (i :: R₁) a R₂ b S) (Term.orders_two.mpr (by simp; omega)))
        (value_mem (t := .two R₁ a (i :: R₂) b S) (Term.orders_two.mpr (by simp; omega))))
        (value_mem (t := .two R₁ a R₂ b (i :: S)) (Term.orders_two.mpr (by simp; omega)))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [Derivation.map_smul]; exact Submodule.smul_mem _ a hy

theorem word_mem (W : List (Fin 3)) (hx : x ∈ E.cls f j) :
    word E.e W x ∈ E.cls f (j + W.length) := by
  induction W with
  | nil => exact hx
  | cons i W ih => exact derive_mem i ih

/-- Derivatives of the function are absorbed in the last word. -/
theorem shift_mem (W : List (Fin 3)) (hx : x ∈ E.cls (word E.e W f) j) :
    x ∈ E.cls f (j + W.length) := by
  refine (Submodule.span_le (p := E.cls f (j + W.length))).mpr ?_ hx
  rintro _ ⟨t,ht,rfl⟩
  cases t with
  | one R a S =>
    obtain ⟨h₁,h₂,h₃⟩ := (Term.orders_one (a := a)).mp ht
    rw [value,← word_append]
    exact value_mem (t := .one R a (S ++ W)) (Term.orders_one.mpr (by simp; omega))
  | two R₁ a R₂ b S =>
    obtain ⟨h₁,h₂⟩ := (Term.orders_two (a := a) (b := b)).mp ht
    rw [value,← word_append]
    exact value_mem (t := .two R₁ a R₂ b (S ++ W)) (Term.orders_two.mpr (by simp; omega))

variable (E)

/-- The commutator with one derivative has the products of `Term.orders_single`. -/
theorem lap_commutator_mem (m : Fin 3) (f : B) :
    E.lap (E.e m f) - E.e m (E.lap f) ∈ E.cls f 1 := by
  have h₁ (i k : Fin 3) (a : Entry) : E.e i (E.entry a) * E.e k f ∈ E.cls f 1 :=
    value_mem (t := .one [i] a [k]) (Term.orders_single.mpr (.inl ⟨i,a,k,rfl⟩))
  have h₂ (i k : Fin 3) (a : Entry) : E.entry a * E.e i (E.e k f) ∈ E.cls f 1 :=
    value_mem (t := .one [] a [i,k]) (Term.orders_single.mpr (.inr (.inl ⟨a,i,k,rfl⟩)))
  have h₃ (k : Fin 3) (a b : Entry) : E.entry a * E.entry b * E.e k f ∈ E.cls f 1 :=
    value_mem (t := .two [] a [] b [k]) (Term.orders_single.mpr (.inr (.inr ⟨a,b,k,rfl⟩)))
  rw [lap_commutator]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · refine Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun p _ =>
      Submodule.add_mem _ ?_ ?_
    · rw [c,map_sub,sub_mul]
      exact Submodule.sub_mem _ (h₁ l p (l,p,m)) (h₁ l p (m,p,l))
    · rw [c,mul_add,sub_mul,sub_mul]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (h₂ l p (l,p,m)) (h₂ l p (m,p,l)))
        (Submodule.sub_mem _ (h₂ p l (l,p,m)) (h₂ p l (m,p,l)))
  · refine Submodule.sum_mem _ fun l _ => ?_
    rw [β,map_sum,Finset.sum_mul]
    exact Submodule.sum_mem _ fun i _ => h₁ m l (i,l,i)
  · refine Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun p _ => ?_
    rw [β,c,Finset.sum_mul,Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_sub,sub_mul]
    exact Submodule.sub_mem _ (h₃ p (i,l,i) (m,p,l)) (h₃ p (i,l,i) (l,p,m))

/-- The commutator with a word. The formula for ordered words moves the bracket to each position,
and the prefix acts by the product rule. -/
theorem word_commutator_mem (W : List (Fin 3)) (f : B) :
    E.lap (word E.e W f) - word E.e W (E.lap f) ∈ E.cls f W.length := by
  rw [word_commutator]
  refine Submodule.sum_mem _ fun k _ => ?_
  have h := word_mem (W.take k) (shift_mem (W.drop (k+1))
    (E.lap_commutator_mem W[k] (word E.e (W.drop (k+1)) f)))
  have hl : 1 + (W.drop (k+1)).length + (W.take k).length = W.length := by
    have := k.2
    rw [List.length_drop,List.length_take]
    omega
  rwa [hl] at h

end LeafAlgebra

/-! ### Universal coefficients -/

section Universal

variable {ι : Type*} {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra ℝ (B i)]

/-- Componentwise derivations on a product. -/
def productDer (δ : ∀ i, Derivation ℝ (B i) (B i)) : Derivation ℝ (∀ i, B i) (∀ i, B i) :=
  Derivation.mk' (LinearMap.pi fun i => (δ i : B i →ₗ[ℝ] B i) ∘ₗ LinearMap.proj i)
    fun x y => funext fun i => (δ i).leibniz (x i) (y i)

/-- The product of a family of leaf algebras. -/
def LeafAlgebra.product (E : ∀ i, LeafAlgebra (B i)) : LeafAlgebra (∀ i, B i) where
  e l := productDer fun i => (E i).e l
  r l p m i := (E i).r l p m
  bracket l m f := funext fun i => by
    rw [Finset.sum_apply]
    exact (E i).bracket l m (f i)

variable (E : ∀ i, LeafAlgebra (B i))

theorem word_product (W : List (Fin 3)) (f : ∀ i, B i) (i : ι) :
    word (LeafAlgebra.product E).e W f i = word (E i).e W (f i) := by
  induction W with
  | nil => rfl
  | cons l W ih => exact congrArg ((E i).e l) ih

theorem lap_product (f : ∀ i, B i) (i : ι) :
    (LeafAlgebra.product E).lap f i = (E i).lap (f i) := by
  have hβ (l : Fin 3) : (LeafAlgebra.product E).β l i = (E i).β l := Finset.sum_apply _ _ _
  rw [LeafAlgebra.lap,Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => congrArg₂ (· - ·) rfl (congrArg (· * _) (hβ l))

theorem value_product (f : ∀ i, B i) (t : Term) (i : ι) :
    (LeafAlgebra.product E).value f t i = (E i).value (f i) t := by
  cases t with
  | one R a S =>
    exact congrArg₂ (· * ·) (word_product E R _ i) (word_product E S f i)
  | two R₁ a R₂ b S =>
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (word_product E R₁ _ i) (word_product E R₂ _ i))
      (word_product E S f i)

/-- A leaf algebra with one of its elements. -/
structure LeafModel where
  carrier : Type u
  [ring : CommRing carrier]
  [algebra : Algebra ℝ carrier]
  leaf : LeafAlgebra carrier
  point : carrier

attribute [instance] LeafModel.ring LeafModel.algebra

/-- The coefficients of the commutator with a word are real numbers that do not depend on the leaf,
the frame or the function. -/
theorem universal_commutator (W : List (Fin 3)) : ∃ c : Term →₀ ℝ,
    (∀ t ∈ c.support, t.Orders W.length) ∧
    ∀ {B : Type u} [CommRing B] [Algebra ℝ B] (E : LeafAlgebra B) (f : B),
      E.lap (word E.e W f) - word E.e W (E.lap f) = c.sum fun t a => a • E.value f t := by
  let E := LeafAlgebra.product fun m : LeafModel.{u} => m.leaf
  let F : ∀ m : LeafModel.{u}, m.carrier := fun m => m.point
  obtain ⟨c,hc,h⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp
    (E.word_commutator_mem W F)
  refine ⟨c,fun t ht => hc ht,fun {B} _ _ E' f => ?_⟩
  let m : LeafModel.{u} := ⟨B,E',f⟩
  have h' := congrFun h m
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply] at h'
  have h₁ : E.lap (word E.e W F) m = E'.lap (word E'.e W f) :=
    (lap_product _ _ m).trans (congrArg E'.lap (word_product _ W F m))
  have h₂ : word E.e W (E.lap F) m = word E'.e W (E'.lap f) :=
    (word_product _ W _ m).trans (congrArg (word E'.e W) (lap_product _ F m))
  have hl : (E.lap (word E.e W F) - word E.e W (E.lap F)) m =
      E'.lap (word E'.e W f) - word E'.e W (E'.lap f) := by
    rw [← h₁,← h₂]
    rfl
  rw [Finsupp.sum,← hl,← h']
  exact Finset.sum_congr rfl fun t _ => congrArg (c t • ·)
    (value_product (fun m : LeafModel.{u} => m.leaf) F t m)

end Universal

end Curvature.Connection.Words
