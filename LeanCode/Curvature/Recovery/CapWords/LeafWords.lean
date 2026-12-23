import Curvature.Recovery.CapProducts.Fields
import Curvature.Recovery.CapWords.LongProducts
import Curvature.Recovery.TimeWord.LeafCurvature

/-!
# Intrinsic and ordered derivatives on a leaf as combinations of products

For Lemma `st:fd177-1:curvature` and Proposition `st:a25-cap-data:restart`. On a leaf in vacuum let
`U_p` be the entries of `d^p A` with weight `p+1` and `P_p` the entries of `d^p 𝐑` with weight
`p+2`. The components of `k` are in `U_0`, those of `Ric` are combinations of `P_0` and `U_0 U_0`.
By the conversion of intrinsic into ordered derivatives the components of `∇^n k` and `∇^n Ric` are
the words `d^n [k]` and `d^n [Ric]` plus products with one factor more. All budgets depend only on
the order.
-/

open Filter Module Set
open scoped ContDiff Manifold Pointwise Topology
noncomputable section

namespace Curvature.Recovery.CapWords

open CapProducts
open Connection (D Level Setting)
open Connection.Words (Entry composite composite_append composite_smooth)
open Conversion (Product Product.onLeaf arrays component correction correction_mem jets_entry label
  labels lead_label ricciTensor secondTensor)

section Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t)
  {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}

/-- The products of weight `w` of entries of `d^p A` (weight `p+1`) and `d^p 𝐑` (weight `p+2`) on a
leaf, with at least `m` factors and at most `r` curvature factors. -/
abbrev leafLong (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M) (m r w : ℕ) : Set (N → ℝ) :=
  long J (C.leafE J j) (fun x => spaceArray C (j x)) (fun x => curvatureField C (j x)) m r w

variable (L : Level I J t s j)

include L in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem leaf_array_smooth {κ : Type*} {U : M → κ → ℝ} (hU : SmoothArray I U) (b : κ) :
    SmoothScalar J fun x => U (j x) b := (hU b).comp L.extension

include L in
theorem leaf_entries {κ : Type*} {U : M → κ → ℝ} (hU : SmoothArray I U) {f : M → ℝ} {k : ℝ} {p : ℕ}
    (h : Combo (entries I (slabFrame C) p U) k f) :
    Combo (entries J (C.leafE J j) p fun x => U (j x)) k fun x => f (j x) := by
  rw [entries_restrict C L hU]
  exact h.restrict j

include L in
theorem rotation_leaf (a : Entry) : Combo (entries J (C.leafE J j) 0 fun x => spaceArray C (j x)) 1
    fun x => C.r a.1 (j x) a.2.1 a.2.2 :=
  leaf_entries C L (spaceArray_smooth C) (r_combo C _ _ _)

include L in
/-- The entries of `k` have weight one. -/
theorem second_leaf (a b : Fin 3) : Combo (leafLong C J j 1 0 1) 1 fun x => C.k a b (j x) :=
  (leaf_entries C L (spaceArray_smooth C) (k_combo C a b)).mono first_subset le_rfl

theorem second_component_leaf (v : Fin 2 → Fin 3) :
    Combo (leafLong C J j 1 0 1) 1 (component C L (secondTensor C J j) v) := by
  have h : component C L (secondTensor C J j) v = fun x => C.k (v 0) (v 1) (j x) :=
    funext (Conversion.second_component C L v)
  rw [h]
  exact second_leaf C L _ _

/-- The components `[Ric]_{ab} = -(F_{0a})^0_b + ∑ k_{av} k_{vb}` have weight two. -/
theorem ricci_leaf (hv : C.metric.Vacuum) (v : Fin 2 → Fin 3) :
    Combo (leafLong C J j 1 1 2) 4 (component C L (ricciTensor C L) v) := by
  have he : v = ![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : Combo (leafLong C J j 1 1 2) 1 fun x => C.F 0 (v 0).succ (j x) 0 (v 1).succ :=
    (leaf_entries C L (curvature_smooth C) (F_combo C _ _ _ _)).mono second_subset le_rfl
  have h₂ (m : Fin 3) : Combo (leafLong C J j 1 1 2) 1
      fun x => C.k (v 0) m (j x) * C.k m (v 1) (j x) := by
    have h := combo_mul (second_leaf C L (v 0) m) (second_leaf C L m (v 1))
    rw [one_mul] at h
    exact h.mono (long_mono (by norm_num) (by norm_num)) le_rfl
  have h := h₁.neg.add (Combo.sum_const h₂)
  have hf : component C L (ricciTensor C L) v = (-fun x => C.F 0 (v 0).succ (j x) 0 (v 1).succ) +
      ∑ m, fun x => C.k (v 0) m (j x) * C.k m (v 1) (j x) := funext fun x => by
    rw [Pi.add_apply,Pi.neg_apply,Finset.sum_apply]
    exact (congrArg (component C L (ricciTensor C L) · x) he).trans
      (Conversion.ricci_vacuum C L hv (v 0) (v 1) x)
  rw [hf]
  exact h.mono Subset.rfl (by norm_num)

/-! ### Tensors with components in a class -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Basis ι ℝ Harmonic.X} {b : ℕ}
  {W : Cap.Ambient J N 0 b} (hW : Coarea.RegularTensor J β ∞ W)

/-- The expansion `st:a25-cap-data:conversion` with the coefficients of `correction`. -/
theorem component_jets (n : ℕ) (w : Fin n → Fin 3) (v : Fin b → Fin 3) (p : N) :
    component C L (Cap.jets L.atlas (C.spatial L).toSmoothMetric hW n).val (label w v) p =
      composite J (C.leafE J j) (List.ofFn w) (component C L W v) p +
        (correction n (label w v)).sum fun t a => a * t.onLeaf C L W p := by
  have h := jets_entry (C.smooth_leafE L) L.atlas (C.spatial L).toSmoothMetric hW (n := n)
    (r := fun a q => C.r a.1 (j q) a.2.1 a.2.2) (fun a => (C.smooth_r _ _ _).comp L.extension)
    (fun l i p => C.leafDerivative_frame L p l i) (label w v) p
  rw [Conversion.entry_component C L,Conversion.entry_component C L,lead_label] at h
  rw [h,Product.eval,List.map_nil,List.prod_nil,one_mul]
  rfl

variable {c r : ℕ} {k : ℝ} (h : ∀ v, Combo (leafLong C J j 1 r c) k (component C L W v))

include h in
/-- Ordered words on the components of a tensor. -/
theorem word_combo (V : List (Fin 3)) (v : Fin b → Fin 3) :
    Combo (leafLong C J j 1 r (c + V.length)) (k * c ^ V.length)
      (composite J (C.leafE J j) V (component C L W v)) :=
  combo_word (C.smooth_leafE L) (leaf_array_smooth L (spaceArray_smooth C))
    (leaf_array_smooth L (curvature_smooth C)) (h v) V

include h in
/-- Every correction term of the conversion has at least two factors. -/
theorem correction_combo (hc : 1 ≤ c) (n : ℕ) (w : Fin n → Fin 3) (v : Fin b → Fin 3) :
    Combo (leafLong C J j 2 r (c + n)) (correctionBudget b n * (k * c ^ n))
      (component C L (Cap.jets L.atlas (C.spatial L).toSmoothMetric hW n).val (label w v) -
        composite J (C.leafE J j) (List.ofFn w) (component C L W v)) := by
  have hk : 0 ≤ k := (h v).nonneg
  have he : (component C L (Cap.jets L.atlas (C.spatial L).toSmoothMetric hW n).val (label w v) -
      composite J (C.leafE J j) (List.ofFn w) (component C L W v)) =
        fun p => (correction n (label w v)).sum fun t a => a * t.onLeaf C L W p := by
    funext p
    rw [Pi.sub_apply,component_jets C L hW n w v p,add_sub_cancel_left]
  rw [he]
  refine (finsupp_combo (correction n (label w v)) (k := k * c ^ n) fun t ht => ?_).mono Subset.rfl
    (mul_le_mul_of_nonneg_right (correction_le_budget _) (by positivity))
  obtain ⟨ho,hr⟩ := (Finsupp.mem_supported ℝ _).mp (correction_mem (label w v)) ht
  have hl : t.word.length ≤ n := by
    rw [← ho,Product.order]
    exact Nat.le_add_right _ _
  have hf := eval_combo (P := fun x => curvatureField C (j x)) (C.smooth_leafE L)
    (leaf_array_smooth L (spaceArray_smooth C)) (rotation_leaf C L) t
      (word_combo C L h t.word t.slots)
  rw [ho] at hf
  exact hf.mono (long_mono (Nat.succ_le_succ (List.length_pos_iff.mpr hr)) le_rfl)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.mpr hc) hl) hk)

include h in
/-- An ordered word on the components is a component of the intrinsic derivative up to products
with one factor more. -/
theorem leading_combo (hc : 1 ≤ c) (n : ℕ) (w : Fin n → Fin 3) (v : Fin b → Fin 3) :
    Combo (range (component C L (Cap.jets L.atlas (C.spatial L).toSmoothMetric hW n).val) ∪
      leafLong C J j 2 r (c + n)) (1 + correctionBudget b n * (k * c ^ n))
        (composite J (C.leafE J j) (List.ofFn w) (component C L W v)) := by
  have h₁ := ((Combo.of_mem (mem_range_self (f := component C L
    (Cap.jets L.atlas (C.spatial L).toSmoothMetric hW n).val) (label w v))).mono
      (subset_union_left (t := leafLong C J j 2 r (c + n))) le_rfl).sub
        ((correction_combo C L hW h hc n w v).mono subset_union_right le_rfl)
  rwa [sub_sub_cancel] at h₁

include h in
/-- The components of the intrinsic derivative as combinations of ordered products. -/
theorem jets_combo (hc : 1 ≤ c) (n : ℕ) (V : Fin (b+n) → Fin 3) :
    Combo (leafLong C J j 1 r (c + n)) ((1 + correctionBudget b n) * (k * c ^ n))
      (component C L (Cap.jets L.atlas (C.spatial L).toSmoothMetric hW n).val V) := by
  obtain ⟨⟨w,v⟩,rfl⟩ := (labels b n).surjective V
  rw [Conversion.labels_apply]
  have h₁ := word_combo C L h (List.ofFn w) v
  rw [List.length_ofFn] at h₁
  have h₂ := h₁.add ((correction_combo C L hW h hc n w v).mono
    (long_mono (by norm_num) le_rfl) le_rfl)
  rw [add_sub_cancel] at h₂
  exact h₂.mono Subset.rfl (by rw [add_mul,one_mul])

end Leaf

end Curvature.Recovery.CapWords
