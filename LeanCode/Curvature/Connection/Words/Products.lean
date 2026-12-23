import Curvature.Connection.Equations.Instance

/-!
# Ordered words of frame derivatives

Lemma `st:fm175-1:ordered-products`. A word is a list of indices, and it acts by the ordered
composite of the derivations of a commutative algebra. A product is expanded over all maps from
the positions of the word to the factors. Each factor receives the subword at its positions in the
original order. Smooth functions with open extensions at a face form such an algebra, so the
formulas hold for smooth vector fields on a manifold and also at a cap.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Words

variable {ι κ : Type*}

/-! ### Subwords -/

section Part

variable [DecidableEq κ]

/-- The subword of `W` at the positions in `σ⁻¹(ν)`, in the original order. -/
def part (W : List ι) (σ : Fin W.length → κ) (ν : κ) : List ι :=
  ((List.finRange W.length).filter fun k => σ k = ν).map W.get

theorem part_nil (σ : Fin ([] : List ι).length → κ) (ν : κ) : part [] σ ν = [] := rfl

/-- The first letter goes to exactly one factor. -/
theorem part_cons (i : ι) (W : List ι) (μ : κ) (σ : Fin W.length → κ) (ν : κ) :
    part (i :: W) (Fin.cons μ σ : Fin (W.length+1) → κ) ν =
      if μ = ν then i :: part W σ ν else part W σ ν := by
  have h : ((List.finRange W.length).map Fin.succ).filter
      (fun k => (Fin.cons μ σ : Fin (W.length+1) → κ) k = ν) =
        ((List.finRange W.length).filter fun k => σ k = ν).map Fin.succ := by
    rw [List.filter_map]
    rfl
  have h₀ : part (i :: W) (Fin.cons μ σ : Fin (W.length+1) → κ) ν =
      ((0 :: (List.finRange W.length).map Fin.succ).filter
        fun k => (Fin.cons μ σ : Fin (W.length+1) → κ) k = ν).map (i :: W).get := by
    rw [← List.finRange_succ]
    rfl
  rw [h₀,List.filter_cons,h,Fin.cons_zero]
  by_cases hμ : μ = ν
  · rw [if_pos (decide_eq_true hμ),if_pos hμ,List.map_cons,List.map_map]
    rfl
  · rw [if_neg (by simpa using hμ),if_neg hμ,List.map_map]
    rfl

theorem part_sublist (W : List ι) (σ : Fin W.length → κ) (ν : κ) : (part W σ ν).Sublist W := by
  have h := (List.filter_sublist (p := fun k => decide (σ k = ν))
    (l := List.finRange W.length)).map W.get
  rwa [List.map_get_finRange] at h

/-- The subwords use every letter exactly once. -/
theorem part_length [Fintype κ] (W : List ι) (σ : Fin W.length → κ) :
    ∑ ν, (part W σ ν).length = W.length := by
  induction W with
  | nil => simp [part]
  | cons i W ih =>
    have hσ : σ = (Fin.cons (σ 0) (Fin.tail σ) : Fin (W.length+1) → κ) :=
      (Fin.cons_self_tail σ).symm
    rw [hσ]
    have h (ν : κ) : (part (i :: W) (Fin.cons (σ 0) (Fin.tail σ) : Fin (W.length+1) → κ) ν).length =
        (if σ 0 = ν then 1 else 0) + (part W (Fin.tail σ) ν).length := by
      rw [part_cons]
      split_ifs <;> simp [add_comm]
    simp only [h,Finset.sum_add_distrib,ih,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [List.length_cons,add_comm]

end Part

/-! ### Words of derivations -/

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (D : ι → Derivation ℝ B B)

/-- The composite `D_{i₁} ⋯ D_{i_j}`. The empty word is the identity. -/
def word : List ι → B →ₗ[ℝ] B
  | [] => LinearMap.id
  | i :: W => (D i : B →ₗ[ℝ] B) ∘ₗ word W

theorem word_nil (f : B) : word D [] f = f := rfl
theorem word_cons (i : ι) (W : List ι) (f : B) : word D (i :: W) f = D i (word D W f) := rfl

theorem word_append (V W : List ι) (f : B) : word D (V ++ W) f = word D V (word D W f) := by
  induction V with
  | nil => rfl
  | cons i V ih => rw [List.cons_append,word_cons,word_cons,ih]

theorem word_one {W : List ι} (h : W ≠ []) : word D W (1 : B) = 0 := by
  induction W with
  | nil => exact absurd rfl h
  | cons i W ih =>
    rw [word_cons]
    rcases eq_or_ne W [] with rfl | hW
    · exact (D i).map_one_eq_zero
    · rw [ih hW,map_zero]

variable [DecidableEq κ]

/-- A derivation of a finite product acts on one factor at a time. -/
theorem derivation_prod (δ : Derivation ℝ B B) (f : κ → B) (s : Finset κ) :
    δ (∏ ν ∈ s, f ν) = ∑ μ ∈ s, ∏ ν ∈ s, Function.update f μ (δ (f μ)) ν := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h (μ : κ) (hμ : μ ∈ s) : ∏ ν ∈ insert a s, Function.update f μ (δ (f μ)) ν =
        f a * ∏ ν ∈ s, Function.update f μ (δ (f μ)) ν := by
      rw [Finset.prod_insert ha,Function.update_of_ne (ne_of_mem_of_not_mem hμ ha).symm]
    rw [Finset.prod_insert ha,der_mul,ih,Finset.sum_insert ha,Finset.sum_congr rfl h,
      Finset.prod_insert ha,Function.update_self,Finset.prod_update_of_notMem ha,Finset.mul_sum]

variable [Fintype κ]

/-- **Lemma `st:fm175-1:ordered-products`, first formula.** The empty product and the empty word
are included. -/
theorem word_prod (W : List ι) (f : κ → B) : word D W (∏ ν, f ν) =
    ∑ σ : Fin W.length → κ, ∏ ν, word D (part W σ ν) (f ν) := by
  induction W with
  | nil =>
    refine Eq.trans ?_ (Fintype.sum_unique fun σ : Fin 0 → κ =>
      ∏ ν, word D (part ([] : List ι) σ ν) (f ν)).symm
    rfl
  | cons i W ih =>
    rw [word_cons,ih,map_sum]
    simp only [derivation_prod]
    refine Eq.trans ?_ ((Fin.consEquiv fun _ : Fin (W.length+1) => κ).sum_comp
      (fun σ : Fin (W.length+1) → κ => ∏ ν, word D (part (i :: W) σ ν) (f ν)))
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.prod_congr rfl fun ν _ => ?_
    change _ = word D (part (i :: W) (Fin.cons μ σ : Fin (W.length+1) → κ) ν) (f ν)
    rw [part_cons]
    rcases eq_or_ne μ ν with rfl | h
    · rw [Function.update_self,if_pos rfl,word_cons]
    · rw [Function.update_of_ne h.symm,if_neg h]

omit [Fintype κ] [DecidableEq κ] in
/-- The product rule for two factors. -/
theorem word_mul (W : List ι) (f h : B) : word D W (f * h) =
    ∑ σ : Fin W.length → Fin 2, word D (part W σ 0) f * word D (part W σ 1) h := by
  have := word_prod D W ![f,h]
  simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using this

omit [Fintype κ] [DecidableEq κ] in
/-- The class form of the product rule. The orders of the two factors add up to `|W|`. -/
theorem word_mul_mem (W : List ι) (f h : B) : word D W (f * h) ∈ Submodule.span ℝ
    {x | ∃ V V' : List ι, V.length + V'.length = W.length ∧ word D V f * word D V' h = x} := by
  rw [word_mul]
  refine Submodule.sum_mem _ fun σ _ => Submodule.subset_span ⟨_,_,?_,rfl⟩
  rw [← part_length W σ,Fin.sum_univ_two]

omit [Fintype κ] [DecidableEq κ] in
/-- **Lemma `st:fm175-1:ordered-products`, second formula.** The commutator of a word with an
arbitrary operator `U`. Linearity of `U` is not used. -/
theorem word_commutator (U : B → B) (W : List ι) (f : B) :
    U (word D W f) - word D W (U f) = ∑ k : Fin W.length, word D (W.take k)
      (U (D W[k] (word D (W.drop (k+1)) f)) - D W[k] (U (word D (W.drop (k+1)) f))) := by
  induction W with
  | nil => simp [word_nil]
  | cons i W ih =>
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := W.length) fun k => word D ((i :: W).take k)
      (U (D (i :: W)[k] (word D ((i :: W).drop (k+1)) f)) -
        D (i :: W)[k] (U (word D ((i :: W).drop (k+1)) f)))).symm
    change U (D i (word D W f)) - D i (word D W (U f)) =
      (U (D i (word D W f)) - D i (U (word D W f))) + ∑ k : Fin W.length, D i (word D (W.take k)
        (U (D W[k] (word D (W.drop (k+1)) f)) - D W[k] (U (word D (W.drop (k+1)) f))))
    rw [← map_sum,← ih,map_sub]
    abel

end Algebra

/-! ### Smooth functions on a manifold -/

section Smooth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) (e : ι → ∀ p : M, TangentSpace I p)

/-- The ordered composite `d_W f` of directional derivatives. -/
def composite : List ι → (M → ℝ) → M → ℝ
  | [], f => f
  | i :: W, f => Connection.D I (e i) (composite W f)

theorem composite_nil (f : M → ℝ) : composite I e [] f = f := rfl
theorem composite_cons (i : ι) (W : List ι) (f : M → ℝ) :
    composite I e (i :: W) f = Connection.D I (e i) (composite I e W f) := rfl

theorem composite_append (V W : List ι) (f : M → ℝ) :
    composite I e (V ++ W) f = composite I e V (composite I e W f) := by
  induction V with
  | nil => rfl
  | cons i V ih => rw [List.cons_append,composite_cons,composite_cons,ih]

variable {I e} [IsManifold I 1 M] (he : ∀ i, SmoothField I (e i))

/-- On smooth functions the composite is the word of the corresponding derivations. -/
theorem word_composite (W : List ι) (f : smoothAlgebra I M) :
    (word (fun i => derivation (he i)) W f).1 = composite I e W f.1 := by
  induction W with
  | nil => rfl
  | cons i W ih =>
    funext p
    rw [composite_cons,← ih]
    rfl

include he

theorem composite_smooth (W : List ι) {f : M → ℝ} (hf : SmoothScalar I f) :
    SmoothScalar I (composite I e W f) :=
  word_composite he W ⟨f,hf⟩ ▸ (word (fun i => derivation (he i)) W ⟨f,hf⟩).2

/-- **Lemma `st:fm175-1:ordered-products`, first formula.** The vector fields and functions are
smooth on a manifold that may have faces. The sum is over all maps of the positions of the word
to the factors. -/
theorem ordered_products [Fintype κ] [DecidableEq κ] (W : List ι) (f : κ → M → ℝ)
    (hf : ∀ ν, SmoothScalar I (f ν)) (p : M) : composite I e W (fun q => ∏ ν, f ν q) p =
      ∑ σ : Fin W.length → κ, ∏ ν, composite I e (part W σ ν) (f ν) p := by
  have h := congrArg (ev I p) (word_prod (fun i => derivation (he i)) W
    fun ν => (⟨f ν,hf ν⟩ : smoothAlgebra I M))
  have hp : (∏ ν, (⟨f ν,hf ν⟩ : smoothAlgebra I M)).1 = fun q => ∏ ν, f ν q :=
    funext fun q => by rw [← ev_apply,map_prod]; rfl
  simp only [map_sum,map_prod,ev_apply,word_composite,hp] at h
  exact h

/-- The product rule for two smooth functions. -/
theorem ordered_product (W : List ι) {f h : M → ℝ} (hf : SmoothScalar I f)
    (hh : SmoothScalar I h) (p : M) : composite I e W (fun q => f q * h q) p =
      ∑ σ : Fin W.length → Fin 2,
        composite I e (part W σ 0) f p * composite I e (part W σ 1) h p := by
  have := ordered_products he W ![f,h] (Fin.forall_fin_two.mpr ⟨hf,hh⟩) p
  simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using this

/-- **Lemma `st:fm175-1:ordered-products`, second formula.** The operator `U` maps smooth functions
to smooth functions. Its linearity is not needed. -/
theorem ordered_commutator {U : (M → ℝ) → M → ℝ}
    (hU : ∀ f, SmoothScalar I f → SmoothScalar I (U f)) (W : List ι) {f : M → ℝ}
    (hf : SmoothScalar I f) (p : M) : operatorComm U (composite I e W) f p =
      ∑ k : Fin W.length, composite I e (W.take k)
        (operatorComm U (Connection.D I (e W[k])) (composite I e (W.drop (k+1)) f)) p := by
  let V (f : smoothAlgebra I M) : smoothAlgebra I M := ⟨U f.1,hU _ f.2⟩
  let δ (i : ι) := derivation (he i)
  let F : smoothAlgebra I M := ⟨f,hf⟩
  have h := congrArg (ev I p) (word_commutator δ V W F)
  have h₁ : ev I p (V (word δ W F) - word δ W (V F)) =
      operatorComm U (composite I e W) f p := by
    change U (word δ W F).1 p - (word δ W (V F)).1 p = _
    rw [word_composite,word_composite]
    rfl
  rw [h₁,map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [ev_apply,word_composite]
  refine congrFun (congrArg (composite I e (W.take k)) (funext fun q => ?_)) p
  rw [← word_composite he (W.drop (k+1)) F]
  rfl

end Smooth

end Curvature.Connection.Words
