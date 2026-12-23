import Curvature.Connection.Words.Commutator
import Curvature.Recovery.TimeWord.Expansion
import Curvature.Recovery.TimeWord.FrameDerivative

/-!
# Converting intrinsic and ordered derivatives on a leaf

Lemma `st:a25-cap-data:conversion`, the expansion. The leaf frame satisfies
`∇_{e_l} e_i = r_l^a_i e_a`. Hence the frame components of `∇^n W` solve the recursion of the module
`Expansion`, and they are the ordered derivatives `d^n [W]` plus a combination of the products
`(∏ d^{p_α} r) d^h [W]` with coefficients that depend on `n` and the rank of `W` alone. The leaf may
have faces.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery.Conversion

open Connection (D Level Setting derivation ev smoothAlgebra)
open Connection.Words (Entry composite word word_composite)

variable {b n : ℕ}

/-! ### Values of the formal products -/

section Frame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- The value `(∏_α d^{p_α} r) d^h u` of a formal product, for the frame `e`, the entries `r` and
the components `u`. All words are ordered. -/
def Product.eval (I : ModelWithCorners ℝ E H) (e : Fin 3 → ∀ y : M, TangentSpace I y)
    (r : Entry → M → ℝ) (u : (Fin b → Fin 3) → M → ℝ) (t : Product b) (p : M) : ℝ :=
  (t.rotations.map fun q => composite I e q.1 (r q.2) p).prod *
    composite I e t.word (u t.slots) p

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {e : Fin 3 → ∀ y : M, TangentSpace I y} (he : ∀ i, SmoothField I (e i))

omit [FiniteDimensional ℝ E] in
theorem ev_value (r : Entry → smoothAlgebra I M) (u : (Fin b → Fin 3) → smoothAlgebra I M)
    (t : Product b) (p : M) :
    ev I p (t.value (fun i => derivation (he i)) r u) =
      t.eval I e (fun a => (r a).1) (fun v => (u v).1) p := by
  have h (W : List (Fin 3)) (f : smoothAlgebra I M) :
      ev I p (word (fun i => derivation (he i)) W f) = composite I e W f.1 p :=
    congrFun (word_composite he W f) p
  rw [Product.value,map_mul,map_list_prod,List.map_map,h,Product.eval]
  exact congrArg (· * _) (congrArg List.prod (List.map_congr_left fun q _ => h _ _))

variable {g : BilinearField I M} {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Basis ι ℝ E}
  {W : Cap.Ambient I M 0 b} (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)
  (hW : Coarea.RegularTensor I β ∞ W)

include he in
/-- The expansion for any smooth frame with `∇_{e_l} e_i = ∑_a r_l^a_i e_a`. -/
theorem jets_entry {r : Entry → M → ℝ} (hr : ∀ a, SmoothScalar I (r a))
    (hc : ∀ l i p, hg.vectorDerivative (e i) p (e l p) = ∑ a, r (l,a,i) p • e a p)
    (K : Fin (b+n) → Fin 3) (p : M) :
    entry e (Cap.jets ha hg hW n).val K p = (lead n K).eval I e r (entry e W) p +
      (correction n K).sum fun t c => c * t.eval I e r (entry e W) p := by
  let X : ∀ n, (Fin (b+n) → Fin 3) → smoothAlgebra I M := fun n K =>
    ⟨entry e (Cap.jets ha hg hW n).val K,entry_smooth ha hg he (Cap.jets ha hg hW n).property K⟩
  let r' : Entry → smoothAlgebra I M := fun a => ⟨r a,hr a⟩
  have hs (n : ℕ) (K : Fin (b+(n+1)) → Fin 3) : X (n+1) K = derivation (he (K 0))
      (X n (Fin.tail K)) - ∑ j, ∑ a, r' (K 0,a,(Fin.tail K : Fin (b+n) → Fin 3) j) *
        X n (Function.update (Fin.tail K) j a) := by
    refine Connection.ev_ext fun q => ?_
    have h := entry_derivative ha hg (ρ := fun l a i => r (l,a,i)) hc
      (Cap.jets ha hg hW n).property he (K 0) (Fin.tail K) q
    rw [Fin.cons_self_tail] at h
    rw [map_sub,map_sum]
    simp only [map_sum,map_mul]
    exact h
  have h := congrArg (ev I p) (recursion_eq (fun i => derivation (he i)) r' (X 0) (X := X)
    (fun _ => rfl) hs n K)
  rw [map_add,ev_value,Product.combine,Finsupp.linearCombination_apply,Finsupp.sum,map_sum] at h
  refine h.trans (congrArg _ (Finset.sum_congr rfl fun t _ => ?_))
  rw [map_smul,ev_value]
  rfl

end Frame

/-! ### Leaves of a setting -/

section Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t)
  {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
  (L : Level I J t s j)

/-- The frame component `[W]_v` of a covariant tensor on a leaf. -/
def component (W : Cap.Ambient J N 0 b) (v : Fin b → Fin 3) (p : N) : ℝ :=
  Tensor.components (C.leafFrame L p) 0 b (W p) (Fin.elim0,v)

/-- The value of a formal product on a leaf. The factors are the ordered derivatives of the
rotation entries `r_l^a_i` and of the components `[W]`. -/
def Product.onLeaf (W : Cap.Ambient J N 0 b) (t : Product b) : N → ℝ :=
  t.eval J (C.leafE J j) (fun a q => C.r a.1 (j q) a.2.1 a.2.2) (component C L W)

theorem entry_component (W : Cap.Ambient J N 0 b) : entry (C.leafE J j) W = component C L W :=
  funext fun v => funext fun p => entry_components (C.leafFrame L p) (C.leafFrame_apply L p) v

end Leaf

/-- **Lemma `st:a25-cap-data:conversion`, the expansion.** For all `n` and `b` there are real
coefficients `c`, fixed before the slab, the frame, the leaf and the tensor, such that for every
smooth covariant tensor `W` of rank `b`

`[∇^n W]_{(w;v)} = d_{w_1} ⋯ d_{w_n} [W]_v + ∑_t c_t (∏_α d^{p_α} r) d^h [W]`

with `h + ∑_α (p_α + 1) = n` and at least one rotation factor in each product `t`. The derivative
slots `w` come first in the label. -/
theorem conversion (b n : ℕ) : ∃ c : (Fin n → Fin 3) → (Fin b → Fin 3) → Product b →₀ ℝ,
    (∀ w v, ∀ t ∈ (c w v).support, t.order = n ∧ t.rotations ≠ []) ∧
    ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
      [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Setting I g t)
      {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
      {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
      (L : Level I J t s j) {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Basis ι ℝ Harmonic.X}
      {W : Cap.Ambient J N 0 b} (hW : Coarea.RegularTensor J β ∞ W)
      (w : Fin n → Fin 3) (v : Fin b → Fin 3) (p : N),
      component C L (Cap.jets L.atlas (C.spatial L).toSmoothMetric hW n).val (label w v) p =
        composite J (C.leafE J j) (List.ofFn w) (component C L W v) p +
          (c w v).sum fun t a => a * t.onLeaf C L W p := by
  refine ⟨fun w v => correction n (label w v),
    fun w v t ht => (Finsupp.mem_supported ℝ _).mp (correction_mem (label w v)) ht,?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C K N _ _ _ J _ s j L ι _ _ β W hW w v p
  have h := jets_entry (C.smooth_leafE L) L.atlas (C.spatial L).toSmoothMetric hW (n := n)
    (r := fun a q => C.r a.1 (j q) a.2.1 a.2.2) (fun a => (C.smooth_r _ _ _).comp L.extension)
    (fun l i p => C.leafDerivative_frame L p l i) (label w v) p
  rw [entry_component C L,entry_component C L,lead_label] at h
  rw [h,Product.eval,List.map_nil,List.prod_nil,one_mul]
  rfl

end Curvature.Recovery.Conversion
