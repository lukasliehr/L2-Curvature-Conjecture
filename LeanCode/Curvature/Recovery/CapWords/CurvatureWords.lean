import Curvature.Recovery.CapWords.LeafWords

/-!
# Ordered derivatives of the curvature on a leaf

The proof of Lemma `st:fd177-1:curvature` on any leaf in vacuum. The frame curvature is a fixed
linear combination of the components of `Ric`, `∇k` and `k ⊗ k`. A word of length `n` on `[Ric]` is
a component of `∇^n Ric` up to products of weight `n+2` with at least two factors. For
`[∇k]_{iab} = e_i k_{ab} - r k - r k` the letter `i` is put innermost, and the resulting word of
length `n+1` on `k` is a component of `∇^{n+1} k` up to such products.
-/

open Filter Module Set
open scoped ContDiff Manifold Pointwise Topology
noncomputable section

namespace Curvature.Recovery.CapWords

open CapProducts
open Connection (D Level Setting)
open Connection.Words (Entry composite composite_append composite_smooth)
open Conversion (component derivativeTensor secondTensor)

section Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t)
  {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
  (L : Level I J t s j) {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Basis ι ℝ Harmonic.X)

theorem component_smooth {β : Basis ι ℝ Harmonic.X} {b : ℕ} {W : Cap.Ambient J N 0 b}
    (hW : Coarea.RegularTensor J β ∞ W) (v : Fin b → Fin 3) :
    SmoothScalar J (component C L W v) := by
  rw [← Conversion.entry_component C L]
  exact Conversion.entry_smooth L.atlas (C.spatial L).toSmoothMetric (C.smooth_leafE L) hW v

/-- The frame components of `∇^n Ric` on a leaf. -/
def leafRicci (n : ℕ) : Set (N → ℝ) :=
  range (component C L (Cap.jets L.atlas (C.spatial L).toSmoothMetric
    ((C.spatial L).toSmoothMetric.regular_ricciJetTensor L.atlas β 0) n).val)

/-- The frame components of `∇^n k` on a leaf. -/
def leafSecond (n : ℕ) : Set (N → ℝ) :=
  range (component C L (Cap.jets L.atlas (C.spatial L).toSmoothMetric (C.regular_leafK L β) n).val)

include L in
theorem second_product (a b c d : Fin 3) :
    Combo (leafLong C J j 2 0 2) 1 fun x => C.k a b (j x) * C.k c d (j x) := by
  have h := combo_mul (second_leaf C L a b) (second_leaf C L c d)
  rwa [one_mul] at h

include L in
theorem rotation_product (i a b c d : Fin 3) :
    Combo (leafLong C J j 2 0 2) 1 fun x => C.r i (j x) a b * C.k c d (j x) := by
  have h := combo_mul (((rotation_leaf C L (i,a,b)).mono first_subset le_rfl)) (second_leaf C L c d)
  rwa [one_mul] at h

/-- The products in `[∇k]_{iab} = e_i k_{ab} - ∑ r_i^c_a k_{cb} - ∑ r_i^c_b k_{ac}`. -/
def slotProducts (j : N → M) (i a b : Fin 3) : N → ℝ :=
  (∑ c, fun x => C.r i (j x) c a * C.k c b (j x)) + ∑ c, fun x => C.r i (j x) c b * C.k a c (j x)

include L in
theorem slot_combo (i a b : Fin 3) : Combo (leafLong C J j 2 0 2) 6 (slotProducts C j i a b) := by
  have h := (Combo.sum_const fun c => rotation_product C L i c a c b).add
    (Combo.sum_const fun c => rotation_product C L i c b a c)
  exact h.mono Subset.rfl (by norm_num)

/-- The words on the components of `∇k`. The derivative slot is the innermost letter. -/
theorem derivative_word (n : ℕ) (w : Fin n → Fin 3) (v : Fin 3 → Fin 3) :
    Combo (leafSecond C L β (n+1) ∪ leafLong C J j 2 0 (n+2))
      (1 + correctionBudget 2 (n+1) + 6 * 2 ^ n)
        (composite J (C.leafE J j) (List.ofFn w) (component C L (derivativeTensor C L) v)) := by
  have hv : v = ![v 0,v 1,v 2] := by
    funext i
    fin_cases i <;> rfl
  let f : N → ℝ := composite J (C.leafE J j) [v 0] (component C L (secondTensor C J j) ![v 1,v 2])
  have hf : component C L (derivativeTensor C L) v =
      fun x => f x - slotProducts C j (v 0) (v 1) (v 2) x := funext fun x => by
    have h₁ : f x = D J (C.leafE J j (v 0)) (fun q => C.k (v 1) (v 2) (j q)) x :=
      congrArg (D J (C.leafE J j (v 0)) · x) (funext (Conversion.second_component C L ![v 1,v 2]))
    rw [h₁,slotProducts,Pi.add_apply,Finset.sum_apply,Finset.sum_apply,← sub_sub]
    exact (congrArg (component C L (derivativeTensor C L) · x) hv).trans
      (Conversion.derivative_component C L (v 0) (v 1) (v 2) x)
  have hs : SmoothScalar J (component C L (secondTensor C J j) ![v 1,v 2]) :=
    component_smooth C L (C.regular_leafK L β) _
  have hl : ∀ F ∈ leafLong C J j 2 0 2, SmoothScalar J F :=
    long_smooth (C.smooth_leafE L) (leaf_array_smooth L (spaceArray_smooth C))
      (leaf_array_smooth L (curvature_smooth C))
  have hw : composite J (C.leafE J j) (List.ofFn w) (component C L (derivativeTensor C L) v) =
      composite J (C.leafE J j) (List.ofFn (Fin.snoc w (v 0) : Fin (n+1) → Fin 3))
        (component C L (secondTensor C J j) ![v 1,v 2]) -
          composite J (C.leafE J j) (List.ofFn w) (slotProducts C j (v 0) (v 1) (v 2)) := by
    funext x
    have ha : List.ofFn (Fin.snoc w (v 0) : Fin (n+1) → Fin 3) = List.ofFn w ++ [v 0] := by
      rw [List.ofFn_succ',List.concat_eq_append,Fin.snoc_last]
      simp only [Fin.snoc_castSucc]
    rw [hf,composite_sub (C.smooth_leafE L) _ (composite_smooth (C.smooth_leafE L) _ hs)
      ((slot_combo C L _ _ _).smooth hl),ha,composite_append]
    rfl
  have h₁ := leading_combo C L (C.regular_leafK L β) (second_component_leaf C L) le_rfl (n+1)
    (Fin.snoc w (v 0)) ![v 1,v 2]
  have h₂ := combo_word (C.smooth_leafE L) (leaf_array_smooth L (spaceArray_smooth C))
    (leaf_array_smooth L (curvature_smooth C)) (slot_combo C L (v 0) (v 1) (v 2)) (List.ofFn w)
  rw [List.length_ofFn] at h₂
  rw [show 1 + (n+1) = n + 2 by omega] at h₁
  rw [Nat.add_comm 2 n] at h₂
  rw [hw]
  exact (h₁.sub (h₂.mono subset_union_right le_rfl)).mono Subset.rfl
    (by simp)

/-! ### The curvature -/

/-- The components of `∇^n Ric` and `∇^{n+1} k` and the products of weight `n+2` with at least two
factors. -/
def leafTargets (n : ℕ) : Set (N → ℝ) :=
  leafRicci C L β n ∪ leafSecond C L β (n+1) ∪ leafLong C J j 2 1 (n+2)

/-- A budget for a word of length `n` on an entry of `Ric`, `∇k` or `k ⊗ k`. -/
def arrayBudget (n : ℕ) : ℝ :=
  1 + correctionBudget 2 n * (4 * 2 ^ n) + (1 + correctionBudget 2 (n+1) + 6 * 2 ^ n) + 2 ^ n

theorem arrayBudget_nonneg (n : ℕ) : 0 ≤ arrayBudget n := by
  have h₁ := correctionBudget_nonneg 2 n
  have h₂ := correctionBudget_nonneg 2 (n+1)
  rw [arrayBudget]
  positivity

theorem array_smooth {β : Basis ι ℝ Harmonic.X} (a : Conversion.Label) :
    SmoothScalar J fun x => Conversion.arrays C L x a := by
  have hk (v : Fin 2 → Fin 3) : SmoothScalar J (component C L (secondTensor C J j) v) :=
    component_smooth C L (C.regular_leafK L β) v
  rcases a with v | v | a
  · exact component_smooth C L
      ((C.spatial L).toSmoothMetric.regular_ricciJetTensor L.atlas β 0) v
  · exact component_smooth C L (Cap.jets L.atlas (C.spatial L).toSmoothMetric
      (C.regular_leafK L (finBasis ℝ Harmonic.X)) 1).property v
  · exact (hk _).mul (hk _)

/-- The words on the components of `Ric`, `∇k` and `k ⊗ k`. -/
theorem array_word (hv : C.metric.Vacuum) (n : ℕ) (w : Fin n → Fin 3) (a : Conversion.Label) :
    Combo (leafTargets C L β n) (arrayBudget n)
      (composite J (C.leafE J j) (List.ofFn w) fun x => Conversion.arrays C L x a) := by
  have h₁ := correctionBudget_nonneg 2 n
  have h₂ := correctionBudget_nonneg 2 (n+1)
  rcases a with v | v | a
  · have h : Combo (leafRicci C L β n ∪ leafLong C J j 2 1 (2+n))
        (1 + correctionBudget 2 n * (4 * (2:ℕ) ^ n))
          (composite J (C.leafE J j) (List.ofFn w) fun x => Conversion.arrays C L x (.inl v)) :=
      leading_combo C L ((C.spatial L).toSmoothMetric.regular_ricciJetTensor L.atlas β 0)
        (ricci_leaf C L hv) (by norm_num) n w v
    refine h.mono (union_subset_union subset_union_left
      (congrArg (leafLong C J j 2 1) (Nat.add_comm 2 n)).le) ?_
    rw [arrayBudget,Nat.cast_ofNat]
    have h₃ : (0:ℝ) ≤ 1 + correctionBudget 2 (n+1) + 6 * 2 ^ n := by positivity
    have h₄ : (0:ℝ) ≤ 2 ^ n := by positivity
    linarith
  · refine (derivative_word C L β n w v).mono (union_subset_union subset_union_right
      (long_mono le_rfl zero_le_one)) ?_
    rw [arrayBudget]
    have h₃ : (0:ℝ) ≤ 1 + correctionBudget 2 n * (4 * 2 ^ n) := by positivity
    have h₄ : (0:ℝ) ≤ 2 ^ n := by positivity
    linarith
  · have h := combo_word (C.smooth_leafE L) (leaf_array_smooth L (spaceArray_smooth C))
      (leaf_array_smooth L (curvature_smooth C)) (combo_mul
        (second_component_leaf C L ![a.1.1,a.1.2]) (second_component_leaf C L ![a.2.1,a.2.2]))
          (List.ofFn w)
    rw [List.length_ofFn,Nat.add_comm (1 + 1) n] at h
    refine h.mono ((long_mono le_rfl (by norm_num)).trans subset_union_right) ?_
    rw [arrayBudget]
    have h₃ : (0:ℝ) ≤ 1 + correctionBudget 2 n * (4 * 2 ^ n) +
      (1 + correctionBudget 2 (n+1) + 6 * 2 ^ n) := by positivity
    push_cast
    norm_num
    linarith

end Leaf

/-- The proof of `st:fd177-1:curvature` on a leaf. The budget is fixed before the data. -/
theorem curvature_word (n : ℕ) : ∃ k : ℝ,
    ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
      [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t)
      {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
      {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
      (L : Level I J t s j) {ι : Type*} [Fintype ι] [DecidableEq ι] (β : Basis ι ℝ Harmonic.X),
      C.metric.Vacuum → ∀ (w : Fin n → Fin 3) (μ ν α α' : Fin 4),
        Combo (leafTargets C L β n) k
          (composite J (C.leafE J j) (List.ofFn w) fun x => C.F μ ν (j x) α α') := by
  obtain ⟨c,hc⟩ := Conversion.curvature_components
  obtain ⟨k,hk⟩ := (Set.finite_range fun i : Fin 4 × Fin 4 × Fin 4 × Fin 4 =>
    ∑ a, |c i.1 i.2.1 i.2.2.1 i.2.2.2 a|).bddAbove
  refine ⟨k * arrayBudget n,?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C K N _ _ _ J _ s j L ι _ _ β hv w μ ν α α'
  have hs (a : Conversion.Label) : SmoothScalar J fun x => Conversion.arrays C L x a :=
    array_smooth C L (β := β) a
  have he : composite J (C.leafE J j) (List.ofFn w) (fun x => C.F μ ν (j x) α α') =
      ∑ a, c μ ν α α' a •
        composite J (C.leafE J j) (List.ofFn w) fun x => Conversion.arrays C L x a := by
    funext x
    have hF : (fun x => C.F μ ν (j x) α α') =
        fun x => ∑ a, c μ ν α α' a * Conversion.arrays C L x a := funext (hc C L hv μ ν α α')
    rw [hF,composite_sum (C.smooth_leafE L) _ _ (fun a => (SmoothScalar.constant _).mul (hs a)),
      Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => composite_const_mul (C.smooth_leafE L) _ _ (hs a) x
  rw [he]
  refine Combo.sum (fun a => (array_word C L β hv n w a).smul _) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hk ⟨(μ,ν,α,α'),rfl⟩) (arrayBudget_nonneg n)

end Curvature.Recovery.CapWords
