import Curvature.Connection.Words.Commutator
import Curvature.Recovery.CapProducts.PotentialSources

/-!
# Differentiated sources and the commutator with a word

Preparation for Lemma `st:fd177-1:word-sources`. The commutator of the leaf Laplacian with a word
of length `n` has universal coefficients, and its products are quadratic and cubic. When the words
of a function of length `m ≥ 1` are single factors of weight `m+c`, all products have the weight
`n+c+2`. A word of length `n` turns the linear source `dY` into `d^(n+1) Y` and the products of
weight three into products of weight `n+3`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Pointwise Topology
noncomputable section

universe u v w

namespace Curvature.Recovery.CapProducts

open Connection (D Setting derivation smoothAlgebra)
open Connection.Words (Term frame_word_commutator ofFrame word word_composite)
open LapseWords (dW)

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (B : Cartan.Potential I M)

/-- The products of `l` factors on the slab, at most `r` of them from `(𝐑,TA)`. -/
abbrev slabProducts (l r w : ℕ) : Set (M → ℝ) :=
  products I (slabFrame C) (connectionArray C B) (sourceArray C) l r w

/-- The class `𝒬_j` on the slab. -/
abbrev slabQuadratic (j : ℕ) : Set (M → ℝ) :=
  quadratic I (slabFrame C) (connectionArray C B) (sourceArray C) j

local notation "𝓔" => entries I (slabFrame C)

variable {C B} {κ : Type*} {U : M → κ → ℝ} {p : ℕ} {k : ℝ} {F f : M → ℝ}

/-- A word on a combination of entries. -/
theorem Combo.dW (h : Combo (𝓔 p U) k F) (hU : SmoothArray I U) (W : List (Fin 3)) :
    Combo (𝓔 (p + W.length) U) k (dW C W F) := by
  have h' := h.word (slabFrame_smooth C) (slab_entries_smooth C hU) W
    (T := 𝓔 (p + W.length) U) zero_le_one fun u hu => Combo.of_mem (entries_word hu W)
  rwa [mul_one] at h'

theorem algebra_word (W : List (Fin 3)) (F : smoothAlgebra I M) :
    (word C.algebra.d W F).1 = LapseWords.dW C W F.1 :=
  word_composite (e := fun i : Fin 3 => C.e i.succ) (fun i => C.smooth i.succ) W F

theorem algebra_lap (F : smoothAlgebra I M) : (C.algebra.lap F).1 = C.lap F.1 :=
  funext fun p => C.ev_lap p F

/-- The products of the commutator with a word of length `n`. The words of `f` of length `m` have
the weight `m+c`. -/
theorem term_combo {n c : ℕ} (hf : SmoothScalar I f)
    (hS : ∀ S : List (Fin 3), 1 ≤ S.length →
      LapseWords.dW C S f ∈ slabProducts C B 1 0 (S.length + c))
    {a : Term} (ha : a.Orders n) :
    Combo (slabQuadratic C B (n + c)) 1 ((ofFrame C.algebra).value ⟨f,hf⟩ a).1 := by
  have hr (R : List (Fin 3)) (x : Fin 3 × Fin 3 × Fin 3) :
      Combo (slabProducts C B 1 0 (R.length + 1)) 1
        (LapseWords.dW C R fun p => C.r x.1 p x.2.1 x.2.2) := by
    have h := (r_combo C x.1 x.2.1 x.2.2).dW (spaceArray_smooth C) R
    rw [zero_add] at h
    exact h.mono (fun u hu => products_first (space_entries hu)) le_rfl
  have hw (R : List (Fin 3)) (x : Fin 3 × Fin 3 × Fin 3) :
      (word (ofFrame C.algebra).e R ((ofFrame C.algebra).entry x)).1 =
        LapseWords.dW C R fun p => C.r x.1 p x.2.1 x.2.2 := algebra_word R _
  have hv (S : List (Fin 3)) : (word (ofFrame C.algebra).e S (⟨f,hf⟩ : smoothAlgebra I M)).1 =
      LapseWords.dW C S f := algebra_word S _
  cases a with
  | one R x S =>
    obtain ⟨-,h₂,h₃⟩ := Term.orders_one.mp ha
    have he : ((ofFrame C.algebra).value ⟨f,hf⟩ (.one R x S)).1 =
        (LapseWords.dW C R fun p => C.r x.1 p x.2.1 x.2.2) * LapseWords.dW C S f := by
      rw [← hw,← hv]
      rfl
    rw [he]
    have h := ((hr R x).mul (Combo.of_mem (hS S h₂))).mono products_mul_subset (mul_one 1).le
    refine h.mono (fun u hu => ?_) le_rfl
    have e : R.length + 1 + (S.length + c) = n + c + 2 := by omega
    exact mem_quadratic (e ▸ hu) le_rfl (by norm_num)
  | two R₁ x R₂ y S =>
    obtain ⟨h₂,h₃⟩ := Term.orders_two.mp ha
    have he : ((ofFrame C.algebra).value ⟨f,hf⟩ (.two R₁ x R₂ y S)).1 =
        (LapseWords.dW C R₁ fun p => C.r x.1 p x.2.1 x.2.2) *
          (LapseWords.dW C R₂ fun p => C.r y.1 p y.2.1 y.2.2) * LapseWords.dW C S f := by
      rw [← hw,← hw,← hv]
      rfl
    rw [he]
    have h₄ := ((hr R₁ x).mul (hr R₂ y)).mono products_mul_subset (mul_one 1).le
    have h := (h₄.mul (Combo.of_mem (hS S h₂))).mono products_mul_subset (mul_one 1).le
    refine h.mono (fun u hu => ?_) le_rfl
    have e : R₁.length + 1 + (R₂.length + 1) + (S.length + c) = n + c + 2 := by omega
    exact mem_quadratic (e ▸ hu) (by norm_num) (by norm_num)

/-- A word of length `n` on a source with the linear part `dY` and products of weight three with
two or three factors. -/
theorem source_word {Y : M → κ → ℝ} (hY : SmoothArray I Y)
    (h : Combo (𝓔 1 Y ∪ (slabProducts C B 2 1 3 ∪ slabProducts C B 3 1 3)) k F)
    (W : List (Fin 3)) : Combo (slabQuadratic C B (W.length + 1) ∪ 𝓔 (W.length + 1) Y)
      (k * 3 ^ W.length) (LapseWords.dW C W F) := by
  have hc := connectionArray_smooth C B
  have hs := sourceArray_smooth C
  have hp {l : ℕ} (hl : 2 ≤ l) (hl' : l ≤ 3) {u : M → ℝ} (hu : u ∈ slabProducts C B l 1 3) :
      Combo (slabQuadratic C B (W.length + 1) ∪ 𝓔 (W.length + 1) Y) (3 ^ W.length)
        (LapseWords.dW C W u) := by
    refine (products_word (slabFrame_smooth C) hc hs hu W).mono (fun v hv => .inl ?_) ?_
    · have e : 3 + W.length = W.length + 1 + 2 := by omega
      exact mem_quadratic (e ▸ hv) hl le_rfl
    · exact pow_le_pow_left₀ (Nat.cast_nonneg l) (by exact_mod_cast hl') _
  refine h.word (slabFrame_smooth C) ?_ W (by positivity) ?_
  · rintro u (hu | hu | hu)
    · exact slab_entries_smooth C hY u hu
    · exact products_smooth (slabFrame_smooth C) hc hs u hu
    · exact products_smooth (slabFrame_smooth C) hc hs u hu
  · rintro u (hu | hu | hu)
    · refine (Combo.of_mem ?_).mono subset_union_right (one_le_pow₀ (by norm_num))
      rw [add_comm]
      exact entries_word hu W
    · exact hp le_rfl (by norm_num) hu
    · exact hp (by norm_num) le_rfl hu

end Slab

/-- The commutator with words of length `n`, with a budget which is chosen before the setting. -/
theorem commutator_combo (n c : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      {C : Setting I g t} {B : Cartan.Potential I M} {f : M → ℝ}, SmoothScalar I f →
      (∀ S : List (Fin 3), 1 ≤ S.length → dW C S f ∈ slabProducts C B 1 0 (S.length + c)) →
      ∀ W : List (Fin 3), W.length = n → Combo (slabQuadratic C B (n + c)) K
        fun p => C.lap (dW C W f) p - dW C W (C.lap f) p := by
  choose k hk h using fun W : Fin n → Fin 3 => frame_word_commutator.{u} (List.ofFn W)
  have h₀ (W : Fin n → Fin 3) : 0 ≤ ∑ a ∈ (k W).support, |k W a| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ W, ∑ a ∈ (k W).support, |k W a|,Finset.sum_nonneg fun W _ => h₀ W,?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C B f hf hS W hW
  subst hW
  have hk' := hk W.get
  have h' := h W.get C.algebra (⟨f,hf⟩ : smoothAlgebra I M)
  rw [List.ofFn_get] at hk' h'
  have h₁ := Combo.of_fintype (K := ∑ a ∈ (k W.get).support, |k W.get a|)
    (S := {x : smoothAlgebra I M | Combo (slabQuadratic C B (W.length + c)) 1 x.1})
    (fun a : (k W.get).support => k W.get a) (fun a => (ofFrame C.algebra).value ⟨f,hf⟩ a)
    (fun a => term_combo hf hS (hk' a a.2))
    (Finset.sum_coe_sort (k W.get).support fun a => |k W.get a|).le
  rw [Finset.sum_coe_sort (k W.get).support
    fun a => k W.get a • (ofFrame C.algebra).value (⟨f,hf⟩ : smoothAlgebra I M) a] at h₁
  have h₂ := h₁.linear (smoothAlgebra I M).val.toLinearMap zero_le_one fun u hu => hu
  rw [mul_one] at h₂
  have he : (smoothAlgebra I M).val.toLinearMap (∑ a ∈ (k W.get).support,
      k W.get a • (ofFrame C.algebra).value (⟨f,hf⟩ : smoothAlgebra I M) a) =
      fun p => C.lap (dW C W f) p - dW C W (C.lap f) p := by
    refine (congrArg (smoothAlgebra I M).val h').symm.trans ?_
    rw [map_sub]
    change (C.algebra.lap (word C.algebra.d W ⟨f,hf⟩)).1 -
      (word C.algebra.d W (C.algebra.lap ⟨f,hf⟩)).1 = _
    rw [algebra_lap,algebra_word,algebra_word,algebra_lap]
    rfl
  rw [he] at h₂
  exact h₂.mono Subset.rfl (Finset.single_le_sum (f := fun W => ∑ a ∈ (k W).support, |k W a|)
    (fun W _ => h₀ W) (Finset.mem_univ W.get))

end Curvature.Recovery.CapProducts
