import Curvature.Connection.Entries
import Curvature.Recovery.LapseWords
import Curvature.Recovery.Lengths

/-!
# Component arrays, frame jets and product classes

Item (2) of `st:remainder-flux:setting`. A finite real array on the slab is a function
`M → κ → ℝ` with the Euclidean length `DivCurl.arrayNorm` of all its entries. A matrix is indexed
by its row and its column. The array of derivatives along a finite list of frame words has the
word as an additional index. Jets, the spatial gradient and the full gradient are special cases.
For matrices with skew lowered entries the full square sum is twice the square sum above the
diagonal, also after any frame words, since the skew relation has constant coefficients. The
product class of finitely many arrays consists of the arrays whose entries are real combinations
of products of one entry of each factor. For finite arrays these are the values of one fixed
multilinear map.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (D Mat Setting Skew lower squares upperSquares word word_lower word_skew)
open Connection.Words (composite composite_append composite_smooth)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq arrayNorm_reindex)
open LapseWords (dW)
open Strategy (Pair)

/-! ### Arrays of matrices -/

section Shapes

variable {M ι κ : Type*}

/-- A scalar field as an array with one entry. -/
def single (f : M → ℝ) (p : M) (_ : Unit) : ℝ := f p

/-- All the entries of a family of matrix fields. -/
def matrices (U : ι → M → Mat) (p : M) (a : ι × Fin 4 × Fin 4) : ℝ := U a.1 p a.2.1 a.2.2

/-- The entries above the diagonal, with the first index lowered. -/
def upper (U : ι → M → Mat) (p : M) (a : ι × Pair) : ℝ := lower (U a.1 p) a.2.val.1 a.2.val.2

theorem single_length (f : M → ℝ) (p : M) : arrayNorm (single f p) = |f p| :=
  DivCurl.arrayNorm_scalar _

theorem upperSquares_pairs (A : Mat) :
    upperSquares A = ∑ a : Pair, A a.val.1 a.val.2 ^ 2 := by
  rw [upperSquares,← Fintype.sum_prod_type' fun i j => if i < j then A i j ^ 2 else 0,
    ← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun a => by simp) fun a : Fin 4 × Fin 4 => A a.1 a.2 ^ 2

/-- The full square sum of skew matrices is twice the sum above the diagonal. -/
theorem skew_squares [Fintype ι] {V : ι → Mat} (h : ∀ i, Skew (V i)) :
    ∑ a : ι × Fin 4 × Fin 4, V a.1 a.2.1 a.2.2 ^ 2 =
      2 * ∑ a : ι × Pair, lower (V a.1) a.2.val.1 a.2.val.2 ^ 2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := (h i).squares_eq.1.trans (h i).squares_eq.2
  rw [upperSquares_pairs] at he
  exact (Fintype.sum_prod_type fun a : Fin 4 × Fin 4 => V i a.1 a.2 ^ 2).trans he

end Shapes

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {β γ ι κ : Type*} {U : M → κ → ℝ}

/-! ### Derivatives along frame words -/

/-- The derivatives of an array along a list of frame words. The letter `0` is the unit normal. -/
def words (W : β → List (Fin 4)) (U : M → κ → ℝ) (p : M) (a : β × κ) : ℝ :=
  composite I C.e (W a.1) (fun q => U q a.2) p

/-- The three spatial derivatives `dU`. -/
def grad (U : M → κ → ℝ) : M → Fin 3 × κ → ℝ := words C (fun i : Fin 3 => [i.succ]) U

/-- The four frame derivatives `(T,d)U`. -/
def full (U : M → κ → ℝ) : M → Fin 4 × κ → ℝ := words C (fun μ : Fin 4 => [μ]) U

/-- The normal derivative `TU`. -/
def time (U : M → κ → ℝ) (p : M) (b : κ) : ℝ := C.T (fun q => U q b) p

/-- The spatial jet `d^r U` over all the words of length `r`. -/
def jet (r : ℕ) (U : M → κ → ℝ) : M → (Fin r → Fin 3) × κ → ℝ :=
  words C (fun w : Fin r → Fin 3 => (List.ofFn w).map Fin.succ) U

theorem grad_apply (p : M) (i : Fin 3) (b : κ) :
    grad C U p (i,b) = C.d (fun q => U q b) p i := rfl

theorem full_apply (p : M) (μ : Fin 4) (b : κ) :
    full C U p (μ,b) = D I (C.e μ) (fun q => U q b) p := rfl

theorem composite_spatial (W : List (Fin 3)) (f : M → ℝ) :
    composite I C.e (W.map Fin.succ) f = dW C W f := by
  induction W with
  | nil => rfl
  | cons i W ih =>
    rw [List.map_cons,Connection.Words.composite_cons,ih]
    rfl

theorem jet_apply (r : ℕ) (p : M) (w : Fin r → Fin 3) (b : κ) :
    jet C r U p (w,b) = dW C (List.ofFn w) (fun q => U q b) p :=
  congrFun (composite_spatial C _ _) p

/-- Derivatives of derivatives are derivatives along the joined words. -/
theorem words_words (W : β → List (Fin 4)) (W' : γ → List (Fin 4)) (p : M) (a : β) (c : γ)
    (b : κ) : words C W (words C W' U) p (a,c,b) =
      composite I C.e (W a ++ W' c) (fun q => U q b) p := by
  rw [composite_append]
  rfl

section Lengths

variable [Fintype κ]

theorem jet_zero (p : M) : arrayNorm (jet C 0 U p) = arrayNorm (U p) := by
  refine Eq.trans (congrArg arrayNorm ?_) (arrayNorm_reindex (Equiv.uniqueProd κ _) (U p))
  funext a
  change composite I C.e ((List.ofFn a.1).map Fin.succ) (fun q => U q a.2) p = U p a.2
  rw [List.ofFn_zero]
  rfl

/-- The jets compose, `|d^(r+s) U| = |d^r d^s U|`. -/
theorem jet_add (r s : ℕ) (p : M) :
    arrayNorm (jet C (r + s) U p) = arrayNorm (jet C r (jet C s U) p) := by
  let e : (Fin r → Fin 3) × (Fin s → Fin 3) × κ ≃ (Fin (r + s) → Fin 3) × κ :=
    (Equiv.prodAssoc _ _ _).symm.trans ((Fin.appendEquiv r s).prodCongr (Equiv.refl κ))
  rw [← arrayNorm_reindex e]
  refine congrArg arrayNorm (funext fun ⟨w,v,b⟩ => ?_)
  change composite I C.e ((List.ofFn (Fin.append w v)).map Fin.succ) (fun q => U q b) p = _
  rw [List.ofFn_fin_append,List.map_append]
  exact (words_words C (fun w : Fin r → Fin 3 => (List.ofFn w).map Fin.succ)
    (fun v : Fin s → Fin 3 => (List.ofFn v).map Fin.succ) p w v b).symm

theorem jet_one (p : M) : arrayNorm (jet C 1 U p) = arrayNorm (grad C U p) := by
  rw [← arrayNorm_reindex (((Equiv.funUnique (Fin 1) (Fin 3)).symm).prodCongr (Equiv.refl κ))]
  refine congrArg arrayNorm (funext fun ⟨i,b⟩ => ?_)
  change composite I C.e ((List.ofFn fun _ : Fin 1 => i).map Fin.succ) (fun q => U q b) p = _
  rw [List.ofFn_succ,List.ofFn_zero]
  rfl

/-- `|d(d^r U)| = |d^(r+1) U|`. -/
theorem grad_jet (r : ℕ) (p : M) :
    arrayNorm (grad C (jet C r U) p) = arrayNorm (jet C (1 + r) U p) := by
  rw [jet_add,jet_one]

/-- The square sum of `(T,d)U`. -/
theorem full_sq (p : M) : arrayNorm (full C U p) ^ 2 =
    arrayNorm (time C U p) ^ 2 + arrayNorm (grad C U p) ^ 2 := by
  rw [arrayNorm_sq,arrayNorm_sq,arrayNorm_sq,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  rfl

end Lengths

/-! ### Skew matrices -/

/-- Derivatives along frame words preserve the skew relation. -/
theorem composite_skew {V : M → Mat} (h : ∀ p, Skew (V p)) (W : List (Fin 4)) (p : M) :
    Skew (Matrix.of fun α β => composite I C.e W (fun q => V q α β) p) ∧
    lower (Matrix.of fun α β => composite I C.e W (fun q => V q α β) p) =
      Matrix.of fun α β => composite I C.e W (fun q => lower (V q) α β) p := by
  have he (V : M → Mat) (W : List (Fin 4)) : word I (W.map C.e) V =
      fun p => Matrix.of fun α β => composite I C.e W (fun q => V q α β) p := by
    induction W with
    | nil => rfl
    | cons μ W ih =>
      rw [List.map_cons,word,ih]
      rfl
  refine ⟨congrFun (he V W) p ▸ word_skew (W.map C.e) h p,?_⟩
  exact ((congrArg lower (congrFun (he V W) p)).symm.trans (word_lower _ V p)).trans
    (congrFun (he (lower ∘ V) W) p)

/-- For skew lowered entries the full square sum is twice the square sum over the pairs
`α < β`, also after any frame words. -/
theorem words_upper [Fintype β] [Fintype ι] (W : β → List (Fin 4)) {V : ι → M → Mat}
    (h : ∀ i p, Skew (V i p)) (p : M) : arrayNorm (words C W (matrices V) p) ^ 2 =
      2 * arrayNorm (words C W (upper V) p) ^ 2 := by
  have hs := skew_squares (ι := β × ι)
    (V := fun a => Matrix.of fun α β => composite I C.e (W a.1) (fun q => V a.2 q α β) p)
    fun a => (composite_skew C (h a.2) (W a.1) p).1
  simp only [(composite_skew C (h _) _ p).2] at hs
  rw [arrayNorm_sq,arrayNorm_sq]
  refine ((Equiv.prodAssoc β ι _).sum_comp _).symm.trans (hs.trans ?_)
  exact congrArg (2 * ·) ((Equiv.prodAssoc β ι _).sum_comp fun a => words C W (upper V) p a ^ 2)

omit [TopologicalSpace M] in
theorem matrices_upper [Fintype ι] {V : ι → M → Mat} (h : ∀ i p, Skew (V i p)) (p : M) :
    arrayNorm (matrices V p) ^ 2 = 2 * arrayNorm (upper V p) ^ 2 := by
  rw [arrayNorm_sq,arrayNorm_sq]
  exact skew_squares fun i => h i p

/-! ### Smooth arrays -/

/-- Every entry is a smooth function, with smooth extensions at the included caps. -/
def SmoothArray (I : ModelWithCorners ℝ E H) (U : M → κ → ℝ) : Prop :=
  ∀ b, SmoothScalar I fun p => U p b

namespace SmoothArray

variable {C}

theorem words (h : SmoothArray I U) (W : β → List (Fin 4)) : SmoothArray I (words C W U) :=
  fun a => composite_smooth (fun i => C.smooth i) (W a.1) (h a.2)

theorem grad (h : SmoothArray I U) : SmoothArray I (grad C U) := h.words _

theorem full (h : SmoothArray I U) : SmoothArray I (full C U) := h.words _

theorem jet (h : SmoothArray I U) (r : ℕ) : SmoothArray I (jet C r U) := h.words _

theorem time (h : SmoothArray I U) : SmoothArray I (time C U) :=
  fun b => (h b).directional (C.smooth 0)

omit [FiniteDimensional ℝ E] in
theorem continuous (h : SmoothArray I U) : Continuous U :=
  continuous_pi fun b => (h b).mdifferentiable.continuous

omit [FiniteDimensional ℝ E] in
theorem measurable [MeasurableSpace M] [BorelSpace M] [Finite κ] (h : SmoothArray I U) :
    Measurable U := measurable_pi_iff.mpr fun b => (h b).mdifferentiable.continuous.measurable

end SmoothArray

/-! ### Product classes -/

section Classes

variable {n : Type*} [Fintype n] {τ : n → Type*} {o : Type*}

/-- The arrays of a given shape with entries in a real space of functions. -/
def arrays (o : Type*) (S : Submodule ℝ (M → ℝ)) : Submodule ℝ (M → o → ℝ) where
  carrier := {V | ∀ b, (fun p => V p b) ∈ S}
  add_mem' h h' b := S.add_mem (h b) (h' b)
  zero_mem' _ := S.zero_mem
  smul_mem' c _ h b := S.smul_mem c (h b)

/-- The real combinations of the products of one entry of each factor. -/
def products (X : ∀ i, M → τ i → ℝ) : Submodule ℝ (M → ℝ) :=
  Submodule.span ℝ (range fun (a : ∀ i, τ i) p => ∏ i, X i p (a i))

/-- The product class `X₁ ⋯ X_l` of the arrays of the shape `o`. -/
def productClass (o : Type*) (X : ∀ i, M → τ i → ℝ) : Submodule ℝ (M → o → ℝ) :=
  arrays o (products X)

omit [TopologicalSpace M] in
/-- The sum of two classes is their sum as real spaces of arrays, entry by entry. -/
theorem arrays_sup (S S' : Submodule ℝ (M → ℝ)) :
    arrays o (S ⊔ S') = arrays o S ⊔ arrays o S' := by
  refine le_antisymm (fun V h => ?_) (sup_le (fun V h b => Submodule.mem_sup_left (h b))
    fun V h b => Submodule.mem_sup_right (h b))
  choose v hv w hw he using fun b => Submodule.mem_sup.mp (h b)
  exact Submodule.mem_sup.mpr ⟨fun p b => v b p,hv,fun p b => w b p,hw,
    funext fun p => funext fun b => congrFun (he b) p⟩

omit [TopologicalSpace M] in
/-- For finite arrays the members of the class are the values of a fixed multilinear map. The
coefficients are constant on the slab. -/
theorem mem_productClass [DecidableEq n] [∀ i, Fintype (τ i)] {X : ∀ i, M → τ i → ℝ}
    {V : M → o → ℝ} :
    V ∈ productClass o X ↔ ∃ c : o → (∀ i, τ i) → ℝ, ∀ p,
      V p = combination c (fun _ a => a) fun i => X i p := by
  have h (b : o) : (fun p => V p b) ∈ products X ↔ ∃ c : (∀ i, τ i) → ℝ,
      ∑ a, c a • (fun p => ∏ i, X i p (a i)) = fun p => V p b :=
    Submodule.mem_span_range_iff_exists_fun ℝ
  refine (forall_congr' h).trans (Classical.skolem.trans (exists_congr fun c => ?_))
  constructor
  · intro hc p
    funext b
    refine (congrFun (hc b) p).symm.trans ?_
    rw [Finset.sum_apply]
    rfl
  · intro hc b
    funext p
    rw [Finset.sum_apply]
    exact (congrFun (hc p) b).symm

omit [TopologicalSpace M] in
/-- A member of the class is bounded by the product of the lengths of the factors. -/
theorem productClass_le [∀ i, Fintype (τ i)] [Fintype o] {X : ∀ i, M → τ i → ℝ}
    {V : M → o → ℝ} (h : V ∈ productClass o X) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ p, arrayNorm (V p) ≤ K * ∏ i, arrayNorm (X i p) := by
  classical
  obtain ⟨c,hc⟩ := mem_productClass.mp h
  exact ⟨coefficients c,coefficients_nonneg c,fun p => hc p ▸ combination_le c _ _⟩

end Classes

end Curvature.Recovery
