import Curvature.Angular.Assembled.Normals

/-!
# Finite sums of separated normal monomials

For Lemma `st:fd144-1:geometry-degrees`. All vectors and tensors are taken in components of one
orthonormal frame. A term is a real number times powers of `s`, `1+s`, components of
`D, U, V, N, N'` and entries of coefficient tensors, divided by `q^a h^b`. Its inverse degree is
`2a+2b` minus the number of components of `D, U, V`. A function of a point has an expansion of
degree d, if it is a finite sum of terms of degree at most d, which are fixed before the point.
Expansions are closed under sums and products. Since `q = -(D·D)/2` and `h = (1+s)(D·D)/2`, a
numerator q or h counts as two vectors.
-/

open Set
noncomputable section

namespace Curvature.Aggregation.GeometricRows

open Angular.Assembled (NormalMonomial PairScalar PairVector)

/-- The components of two unit normals with `s² < 1`, as functions of a point. -/
structure NormalPairs (X : Type*) where
  n : X → Fin 3 → ℝ
  n' : X → Fin 3 → ℝ
  unit : ∀ x, ∑ i, n x i ^ 2 = 1
  unit' : ∀ x, ∑ i, n' x i ^ 2 = 1
  separated : ∀ x, 0 < 1 - (∑ i, n x i * n' x i) ^ 2

/-- A product of components with entries of type `ℓ`. -/
structure Term (ℓ : Type*) where
  coeff : ℝ
  scalars : List PairScalar
  vectors : List (PairVector × Fin 3)
  a : ℕ
  b : ℕ
  entries : List ℓ

namespace NormalPairs

variable {X : Type*} (N : NormalPairs X)

/-- `s = N·N'`. -/
def s (x : X) : ℝ := ∑ i, N.n x i * N.n' x i

/-- The components of the vectors `D, U, V, N, N', N+N'`. -/
def vec (f : PairVector) (i : Fin 3) (x : X) : ℝ := f.eval (N.s x) (N.n x) (N.n' x) i

theorem h_pos (x : X) : 0 < 1 - N.s x ^ 2 := N.separated x

theorem q_ne (x : X) : N.s x - 1 ≠ 0 := fun h => by
  have h' := N.h_pos x
  rw [sub_eq_zero.mp h] at h'
  norm_num at h'

/-- `q = -(D·D)/2`. -/
theorem q_eq (x : X) : N.s x - 1 = ∑ i, (-1/2:ℝ) * (N.vec .D i x * N.vec .D i x) := by
  have h₁ := N.unit x
  have h₂ := N.unit' x
  simp only [vec,PairVector.eval,Pi.sub_apply,s,Fin.sum_univ_three] at h₁ h₂ ⊢
  linear_combination (1/2:ℝ) * h₁ + (1/2:ℝ) * h₂

/-- `h = (1+s)(D·D)/2`. -/
theorem h_eq (x : X) :
    1 - N.s x ^ 2 = ∑ i, (1/2:ℝ) * ((1 + N.s x) * (N.vec .D i x * N.vec .D i x)) := by
  have h : 1 - N.s x ^ 2 = -(1 + N.s x) * (N.s x - 1) := by ring
  rw [h,N.q_eq x,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end NormalPairs

namespace Term

variable {ℓ : Type*} {X : Type*} (N : NormalPairs X) (val : ℓ → X → ℝ) (t : Term ℓ)

/-- The value of a term at a point. -/
def eval (x : X) : ℝ :=
  t.coeff * (t.scalars.map (PairScalar.eval (N.s x))).prod *
    (t.vectors.map fun v => N.vec v.1 v.2 x).prod *
    (t.entries.map fun l => val l x).prod / ((N.s x - 1) ^ t.a * (1 - N.s x ^ 2) ^ t.b)

/-- The number of components of `D, U, V`. -/
def small : ℕ := (t.vectors.map fun v => v.1.small).sum

/-- The inverse degree `2a+2b-m`. -/
def degree : ℤ := 2 * t.a + 2 * t.b - t.small

/-- The normal monomial of a term, without internal pairs. -/
def monomial : NormalMonomial t.vectors.length :=
  ⟨t.scalars,[],fun i => (t.vectors.get i).1,t.a,t.b⟩

/-- The product of two terms. -/
def mul (t u : Term ℓ) : Term ℓ :=
  ⟨t.coeff * u.coeff,t.scalars ++ u.scalars,t.vectors ++ u.vectors,t.a + u.a,t.b + u.b,
    t.entries ++ u.entries⟩

theorem mul_eval (t u : Term ℓ) (x : X) :
    (t.mul u).eval N val x = t.eval N val x * u.eval N val x := by
  simp only [eval,mul,List.map_append,List.prod_append,pow_add]
  rw [div_mul_div_comm]
  congr 1 <;> ring

theorem mul_degree (t u : Term ℓ) : (t.mul u).degree = t.degree + u.degree := by
  simp only [degree,small,mul,List.map_append,List.sum_append]
  push_cast
  ring

/-- The degree is the negative power of the monomial. -/
theorem monomial_power : t.monomial.power = -t.degree := by
  have h : ∑ i, (t.monomial.slots i).small = t.small := by
    rw [small,← List.sum_ofFn]
    refine congrArg List.sum ?_
    exact List.ofFn_getElem_eq_map t.vectors fun v => v.1.small
  simp only [NormalMonomial.power,NormalMonomial.small,degree]
  rw [h]
  simp only [monomial,List.map_nil,List.sum_nil]
  push_cast
  ring

/-- The components of the monomial of a term at the indices of its vectors. -/
theorem monomial_value (x : X) :
    t.monomial.value (fun u v => ∑ i, u i * v i) (fun u => u) (N.n x) (N.n' x)
        (fun i => (t.vectors.get i).2) =
      (t.scalars.map (PairScalar.eval (N.s x))).prod *
        (t.vectors.map fun v => N.vec v.1 v.2 x).prod /
          ((N.s x - 1) ^ t.a * (1 - N.s x ^ 2) ^ t.b) := by
  have h : ∏ i, PairVector.eval (N.s x) (N.n x) (N.n' x) (t.monomial.slots i)
      (t.vectors.get i).2 = (t.vectors.map fun v => N.vec v.1 v.2 x).prod := by
    rw [← List.prod_ofFn]
    refine congrArg List.prod ?_
    exact List.ofFn_getElem_eq_map t.vectors fun v => N.vec v.1 v.2 x
  change _ * _ * (∏ i, PairVector.eval (N.s x) (N.n x) (N.n' x) (t.monomial.slots i)
      (t.vectors.get i).2) / _ = _
  rw [h]
  simp only [monomial,List.map_nil,List.prod_nil,mul_one]
  rfl

theorem eval_monomial (x : X) : t.eval N val x = t.coeff *
    t.monomial.value (fun u v => ∑ i, u i * v i) (fun u => u) (N.n x) (N.n' x)
        (fun i => (t.vectors.get i).2) * (t.entries.map fun l => val l x).prod := by
  rw [monomial_value,eval]
  ring

end Term

section Expands

variable {ℓ : Type*} {X : Type*} (N : NormalPairs X) (val : ℓ → X → ℝ)

/-- A finite sum of terms of inverse degree at most d, whose entries lie one by one in the classes
of the list c. The terms are fixed before the point. -/
def Expands (c : List (Set ℓ)) (d : ℤ) (f : X → ℝ) : Prop :=
  ∃ L : List (Term ℓ), (∀ t ∈ L, List.Forall₂ (· ∈ ·) t.entries c ∧ t.degree ≤ d) ∧
    ∀ x, f x = (L.map fun t => t.eval N val x).sum

namespace Expands

variable {N val} {c c' : List (Set ℓ)} {d d' : ℤ} {f g : X → ℝ}

theorem single (t : Term ℓ) (h : List.Forall₂ (· ∈ ·) t.entries c) (hd : t.degree ≤ d)
    (hf : ∀ x, f x = t.eval N val x) : Expands N val c d f :=
  ⟨[t],fun u hu => by rw [List.mem_singleton.mp hu]; exact ⟨h,hd⟩,fun x => by simp [hf x]⟩

theorem congr (h : Expands N val c d f) (hg : ∀ x, g x = f x) : Expands N val c d g := by
  obtain ⟨L,h₁,h₂⟩ := h
  exact ⟨L,h₁,fun x => (hg x).trans (h₂ x)⟩

private theorem class_mono {l : List ℓ} (h : List.Forall₂ (· ∈ ·) l c)
    (hc : List.Forall₂ (· ⊆ ·) c c') : List.Forall₂ (· ∈ ·) l c' := by
  induction h generalizing c' with
  | nil =>
    cases hc
    exact .nil
  | cons h₁ _ ih =>
    cases hc with
    | cons h₂ h₃ => exact .cons (h₂ h₁) (ih h₃)

/-- Larger classes and larger degrees. -/
theorem mono (h : Expands N val c d f) (hc : List.Forall₂ (· ⊆ ·) c c') (hd : d ≤ d') :
    Expands N val c' d' f := by
  obtain ⟨L,h₁,h₂⟩ := h
  exact ⟨L,fun t ht => ⟨class_mono (h₁ t ht).1 hc,(h₁ t ht).2.trans hd⟩,h₂⟩

theorem le (h : Expands N val c d f) (hd : d ≤ d') : Expands N val c d' f := by
  obtain ⟨L,h₁,h₂⟩ := h
  exact ⟨L,fun t ht => ⟨(h₁ t ht).1,(h₁ t ht).2.trans hd⟩,h₂⟩

theorem zero : Expands N val c d fun _ => 0 := ⟨[],fun _ h => by simp at h,fun _ => rfl⟩

theorem add (hf : Expands N val c d f) (hg : Expands N val c d g) :
    Expands N val c d fun x => f x + g x := by
  obtain ⟨L,h₁,h₂⟩ := hf
  obtain ⟨L',h₁',h₂'⟩ := hg
  refine ⟨L ++ L',fun t ht => (List.mem_append.mp ht).elim (h₁ t) (h₁' t),fun x => ?_⟩
  change f x + g x = _
  rw [List.map_append,List.sum_append,h₂ x,h₂' x]

theorem const (r : ℝ) : Expands N val [] 0 fun _ => r :=
  single ⟨r,[],[],0,0,[]⟩ .nil (by simp [Term.degree,Term.small]) fun x => by simp [Term.eval]

theorem mul (hf : Expands N val c d f) (hg : Expands N val c' d' g) :
    Expands N val (c ++ c') (d + d') fun x => f x * g x := by
  obtain ⟨L,h₁,h₂⟩ := hf
  obtain ⟨L',h₁',h₂'⟩ := hg
  refine ⟨L.flatMap fun t => L'.map t.mul,fun t ht => ?_,fun x => ?_⟩
  · obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    refine ⟨List.rel_append (h₁ u hu).1 (h₁' v hv).1,?_⟩
    rw [Term.mul_degree]
    exact add_le_add (h₁ u hu).2 (h₁' v hv).2
  · change f x * g x = _
    rw [h₂ x,h₂' x]
    clear h₁ h₂ h₁' h₂'
    induction L with
    | nil => simp
    | cons t L ih =>
      rw [List.map_cons,List.sum_cons,add_mul,ih,List.flatMap_cons,List.map_append,
        List.sum_append,List.map_map,← List.sum_map_mul_left]
      congr 2
      exact List.map_congr_left fun u _ => (Term.mul_eval N val t u x).symm

theorem smul (r : ℝ) (hf : Expands N val c d f) : Expands N val c d fun x => r * f x := by
  have h := (const (N := N) (val := val) r).mul hf
  rwa [List.nil_append,zero_add] at h

theorem neg (hf : Expands N val c d f) : Expands N val c d fun x => -f x :=
  (hf.smul (-1)).congr fun _ => (neg_one_mul _).symm

theorem sub (hf : Expands N val c d f) (hg : Expands N val c d g) :
    Expands N val c d fun x => f x - g x :=
  (hf.add hg.neg).congr fun _ => sub_eq_add_neg _ _

theorem sum {ι : Type*} (I : Finset ι) {F : ι → X → ℝ} (h : ∀ i ∈ I, Expands N val c d (F i)) :
    Expands N val c d fun x => ∑ i ∈ I, F i x := by
  classical
  induction I using Finset.induction_on with
  | empty => exact zero.congr fun x => Finset.sum_empty
  | insert i I hi ih =>
    exact ((h i (Finset.mem_insert_self i I)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr fun x => Finset.sum_insert hi

/-- A single entry. -/
theorem entry (l : ℓ) {A : Set ℓ} (hl : l ∈ A) : Expands N val [A] 0 (val l) :=
  single ⟨1,[],[],0,0,[l]⟩ (.cons hl .nil) (by simp [Term.degree,Term.small]) fun x => by
    simp [Term.eval]

/-- A component of `D, U, V` has the degree -1, a component of `N, N'` the degree 0. -/
theorem vector (v : PairVector) (i : Fin 3) : Expands N val [] (-v.small) (N.vec v i) :=
  single ⟨1,[],[(v,i)],0,0,[]⟩ .nil (by simp [Term.degree,Term.small]) fun x => by
    simp [Term.eval]

theorem scalar_s : Expands N val [] 0 N.s :=
  single ⟨1,[.s],[],0,0,[]⟩ .nil (by simp [Term.degree,Term.small]) fun x => by
    simp [Term.eval,PairScalar.eval]

theorem scalar_oneAdd : Expands N val [] 0 fun x => 1 + N.s x :=
  single ⟨1,[.oneAdd],[],0,0,[]⟩ .nil (by simp [Term.degree,Term.small]) fun x => by
    simp [Term.eval,PairScalar.eval]

/-- A numerator q counts as two vectors. -/
theorem scalar_q : Expands N val [] (-2) fun x => N.s x - 1 :=
  (sum Finset.univ fun i _ => ((vector .D i).mul (vector .D i)).smul (-1/2)).congr N.q_eq

/-- A numerator h counts as two vectors. -/
theorem scalar_h : Expands N val [] (-2) fun x => 1 - N.s x ^ 2 :=
  (sum Finset.univ fun i _ =>
    (scalar_oneAdd.mul ((vector .D i).mul (vector .D i))).smul (1/2)).congr N.h_eq

theorem inverse_q : Expands N val [] 2 fun x => (N.s x - 1)⁻¹ :=
  single ⟨1,[],[],1,0,[]⟩ .nil (by simp [Term.degree,Term.small]) fun x => by
    simp [Term.eval]

theorem inverse_h : Expands N val [] 2 fun x => (1 - N.s x ^ 2)⁻¹ :=
  single ⟨1,[],[],0,1,[]⟩ .nil (by simp [Term.degree,Term.small]) fun x => by
    simp [Term.eval]

end Expands

end Expands

end Curvature.Aggregation.GeometricRows
