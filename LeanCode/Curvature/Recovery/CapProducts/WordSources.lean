import Curvature.Recovery.CapProducts.CapSources
import Curvature.Recovery.CapProducts.Factors
import Curvature.Recovery.CapProducts.WordCommutator

/-!
# Word sources for the elliptic estimates

Lemma `st:fd177-1:word-sources`. The Laplacian of a word on `A`, `A₀`, `B` or `TB` is the word on
the source and the commutator. The commutator has the class `𝒬_j` and the words on the nonlinear
sources of weight three as well. The linear parts are `d^j 𝐑`, `d^(j+1) A` and `d^j TA`. The entries
of the differentiated arrays are in `L⁶` with first and second derivatives in `L²`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Pointwise Topology
noncomputable section

universe u v w

namespace Curvature.Recovery.CapProducts

open Connection (Setting)
open Green (covectorLength)
open Harmonic (X laplacian volumeMeasure)
open LapseWords (dW)
open LeafHessian (length_continuous second_continuous)
open Strategy (Pair)
open WeylArray (epsilon)

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (B : Cartan.Potential I M)

local notation "𝓔" => entries I (slabFrame C)

/-! ### Products of weight three -/

/-- The products of weight three with two or three factors and at most one factor `(𝐑,TA)`. -/
abbrev cubicSource : Set (M → ℝ) := slabProducts C B 2 1 3 ∪ slabProducts C B 3 1 3

variable {C B}

theorem pair_source {u v : M → ℝ} (hu : u ∈ 𝓔 0 (connectionArray C B))
    (hv : v ∈ 𝓔 1 (connectionArray C B)) : u * v ∈ cubicSource C B :=
  .inl (products_mono (products_mul (products_first hu) (products_first hv)) (Nat.zero_le 1))

theorem rate_source {u v : M → ℝ} (hu : u ∈ 𝓔 0 (connectionArray C B))
    (hv : v ∈ 𝓔 0 (spaceRate C)) : u * v ∈ cubicSource C B :=
  .inl (products_mul (products_first hu) (products_second (spaceRate_entries hv)))

theorem triple_source {u v w : M → ℝ} (hu : u ∈ 𝓔 0 (connectionArray C B))
    (hv : v ∈ 𝓔 0 (connectionArray C B)) (hw : w ∈ 𝓔 0 (connectionArray C B)) :
    u * v * w ∈ cubicSource C B :=
  .inr (products_mono (products_mul (products_mul (products_first hu) (products_first hv))
    (products_first hw)) (Nat.zero_le 1))

variable (C B)

theorem spaceSource_subset : spaceSource C ⊆ 𝓔 1 (curvatureField C) ∪ cubicSource C B := by
  refine union_subset_union_right _ ?_
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact pair_source (space_entries hu) (space_entries hv)

theorem temporalSource_subset : temporalSource C B ⊆ cubicSource C B := by
  rintro _ (⟨u,hu,v,(hv | hv) | hv,rfl⟩ | ⟨_,⟨u,hu,v,hv,rfl⟩,w,hw,rfl⟩)
  · exact pair_source hu (space_entries hv)
  · exact pair_source hu (time_entries hv)
  · exact rate_source hu hv
  · exact triple_source hu hv hw

theorem potentialSource_subset : potentialSource C B ⊆ cubicSource C B := by
  rintro _ ((⟨u,hu,v,hv,rfl⟩ | ⟨u,hu,v,(hv | hv) | hv,rfl⟩) | ⟨_,⟨u,hu,v,hv,rfl⟩,w,hw,rfl⟩)
  · exact rate_source hu hv
  · exact pair_source hu (space_entries hv)
  · exact pair_source hu (grad_entries hv)
  · exact pair_source hu (rate_entries hv)
  · exact triple_source hu hv hw

/-- An entry of a curl has two first derivatives. -/
theorem curl_entry {κ : Type*} {Y : M → Fin 3 × κ → ℝ} (hY : SmoothArray I Y) (a : Fin 3 × κ) :
    Combo (𝓔 1 Y) 2 fun p => curl C Y p a := by
  have h : Combo (𝓔 1 Y) 2 (∑ x : Fin 3 × Fin 3, epsilon a.1 x.1 x.2 •
      Connection.D I (C.e x.1.succ) fun q => Y q (x.2,a.2)) := by
    refine Combo.sum (fun x => ((Combo.of_mem (value_mem (U := Y) (x.2,a.2))).d hY x.1).smul _) ?_
    rw [← Finset.sum_mul,Fintype.sum_prod_type,epsilon_sum,mul_one]
  have he : (fun p => curl C Y p a) = ∑ x : Fin 3 × Fin 3, epsilon a.1 x.1 x.2 •
      Connection.D I (C.e x.1.succ) fun q => Y q (x.2,a.2) := funext fun p => by
    rw [Finset.sum_apply,Fintype.sum_prod_type]
    rfl
  rw [he]
  exact h

/-! ### The rows on the slab -/

variable {C B} {κ κ' : Type*} [Fintype κ] {U : M → κ → ℝ} {Y : M → κ' → ℝ} {n : ℕ} {k K : ℝ}

omit [Fintype κ] in
theorem lap_jet_entry (w : Fin n → Fin 3) (b : κ) : (fun p => lapField C (jet C n U) p (w,b)) =
    C.lap (dW C (List.ofFn w) fun q => U q b) := by
  have h : (fun q => jet C n U q (w,b)) = dW C (List.ofFn w) fun q => U q b :=
    funext fun q => jet_apply C n q w b
  funext p
  rw [lapField,h]

/-- The word on the source and the commutator represent the Laplacian of `d^n U`. -/
theorem row_represented (hY : SmoothArray I Y)
    (hs : ∀ b, Combo (𝓔 1 Y ∪ cubicSource C B) k (C.lap fun q => U q b))
    (hc : ∀ b (W : List (Fin 3)), W.length = n → Combo (slabQuadratic C B (n + 1)) K fun p =>
      C.lap (dW C W fun q => U q b) p - dW C W (C.lap fun q => U q b) p) :
    Represented (slabQuadratic C B (n + 1) ∪ 𝓔 (n + 1) Y)
      (Fintype.card ((Fin n → Fin 3) × κ) * (k * 3 ^ n + K)) (lapField C (jet C n U)) := by
  refine .of_entries fun ⟨w,b⟩ => ?_
  have hl : (List.ofFn w).length = n := List.length_ofFn
  have h₁ := source_word hY (hs b) (List.ofFn w)
  rw [hl] at h₁
  have h₂ := (hc b (List.ofFn w) hl).mono
    (S' := slabQuadratic C B (n + 1) ∪ 𝓔 (n + 1) Y) subset_union_left le_rfl
  have he : C.lap (dW C (List.ofFn w) fun q => U q b) =
      dW C (List.ofFn w) (C.lap fun q => U q b) + fun p =>
        C.lap (dW C (List.ofFn w) fun q => U q b) p -
          dW C (List.ofFn w) (C.lap fun q => U q b) p := funext fun p => by
    rw [Pi.add_apply]
    ring
  rw [lap_jet_entry,he]
  exact h₁.add h₂

end Slab

/-! ### Regularity of the entries on a cap -/

section Cap

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {η L CS CH : ℝ} {κ : Type*} [Fintype κ] {U : M → κ → ℝ} {n : ℕ} {s : P.J}

/-- A smooth function on the cap in `L⁶` with first and second ordered derivatives in `L²`. -/
structure EntryRegular (P : FramedProduct C 0 S Λ) (s : P.J) (z : X → ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ z
  six : MemLp z 6 (volumeMeasure (C.spatial (P.slab.level s)))
  first : MemLp (covectorLength (inducedField 𝓘(ℝ,X) I (P.leaf s) g) (mvfderiv 𝓘(ℝ,X) z)) 2
    (volumeMeasure (C.spatial (P.slab.level s)))
  second : MemLp (LeafHessian.second (spatialFrame C (P.slab.level s)) z) 2
    (volumeMeasure (C.spatial (P.slab.level s)))

/-- The entries of `d^n U` are regular when `d^(n+1) U` and `d^(n+2) U` are in `L²` and `d^n U` is
in `L²` for positive `n` or in `L⁶` for `n = 0`. -/
theorem jet_regular (h : CapSetting P B η L CS CH) (hU : SmoothArray I U)
    (h₀ : P.slab.leaves.slice 6 (jet C n U) s < ⊤ ∨ P.slab.leaves.slice 2 (jet C n U) s < ⊤)
    (h₁ : P.slab.leaves.slice 2 (jet C (n + 1) U) s < ⊤)
    (h₂ : P.slab.leaves.slice 2 (jet C (n + 2) U) s < ⊤) (b : (Fin n → Fin 3) × κ) :
    EntryRegular P s fun x => jet C n U (P.leaf s x) b := by
  have hz : (fun x => jet C n U (P.leaf s x) b) ∈
      entries 𝓘(ℝ,X) (capFrame P s) n fun x => U (P.leaf s x) := by
    rw [entries_restrict C (P.slab.level s) hU]
    refine ⟨fun p => jet C n U p b,⟨b,?_⟩,rfl⟩
    funext p
    rw [frameJet_slab]
  obtain ⟨hs,hz₀,hz₁,hz₂⟩ := entry_norms hU hz
  have hd : MemLp (covectorLength (inducedField 𝓘(ℝ,X) I (P.leaf s) g)
      (mvfderiv 𝓘(ℝ,X) fun x => jet C n U (P.leaf s x) b)) 2
        (volumeMeasure (C.spatial (P.slab.level s))) :=
    ⟨(length_continuous (C.spatial (P.slab.level s)) hs).aestronglyMeasurable,
      (hz₁ 2).trans_lt h₁⟩
  refine ⟨hs,⟨hs.continuous.aestronglyMeasurable,?_⟩,hd,
    ⟨(second_continuous _ (C.spatial (P.slab.level s)) hs).aestronglyMeasurable,
      (hz₂ 2).trans_lt h₂⟩⟩
  rcases h₀ with h₀ | h₀
  · exact (hz₀ 6).trans_lt h₀
  · exact ((h.scalar s).embedding _ hs ⟨2,by norm_num,by norm_num,
      hs.continuous.aestronglyMeasurable,(hz₀ 2).trans_lt h₀⟩ hd).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hd.2)

theorem slice_jet_zero (p : ℝ≥0∞) (U : M → κ → ℝ) (s : P.J) :
    P.slab.leaves.slice p (jet C 0 U) s = P.slab.leaves.slice p U s :=
  congrArg (fun u => eLpNorm u p (P.slab.leaves.measure s))
    (funext fun x => jet_zero C (P.leaf s x))

theorem slice_jet_grad (p : ℝ≥0∞) (U : M → κ → ℝ) (n : ℕ) (s : P.J) :
    P.slab.leaves.slice p (jet C (n + 1) U) s = P.slab.leaves.slice p (jet C n (grad C U)) s :=
  congrArg (fun u => eLpNorm u p (P.slab.leaves.measure s))
    (funext fun x => (jet_grad U n (P.leaf s x)).symm)

variable (h : CapSetting P B η L CS CH) (s)
include h

/-- The bounds (a) in `L⁶` make the arrays of order zero finite. -/
theorem low_six : P.slab.leaves.slice 6 (spaceArray C) s < ⊤ ∧
    P.slab.leaves.slice 6 (timeArray C) s < ⊤ ∧ P.slab.leaves.slice 6 (rateArray C B) s < ⊤ := by
  have hs := (h.low s).trans_lt ENNReal.ofReal_lt_top
  have hm : P.slab.leaves.slice 6 (spaceArray C) s ≤
      P.slab.leaves.meet (upper C.spatialA) [2,6] s := P.slab.leaves.slice_le_meet (by simp) s
  refine ⟨(hm.trans ?_).trans_lt hs,lt_of_le_of_lt ?_ hs,lt_of_le_of_lt ?_ hs⟩
  · exact (((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add).trans le_self_add
  · exact (((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add).trans le_self_add
  · exact le_add_self.trans le_self_add

theorem space_regular (n : ℕ) (b : (Fin n → Fin 3) × Fin 3 × Pair) :
    EntryRegular P s fun x => jet C n (spaceArray C) (P.leaf s x) b :=
  jet_regular h (spaceArray_smooth C) (.inr (h.finite n s).2.1) (h.finite (n + 1) s).2.1
    (h.finite (n + 2) s).2.1 b

theorem time_regular (n : ℕ) (b : (Fin n → Fin 3) × Unit × Pair) :
    EntryRegular P s fun x => jet C n (timeArray C) (P.leaf s x) b := by
  refine jet_regular h (timeArray_smooth C) ?_ (h.finite_pos n s).1 (h.finite_pos (n + 1) s).1 b
  cases n with
  | zero => exact .inl ((slice_jet_zero 6 (timeArray C) s).trans_lt (low_six s h).2.1)
  | succ n => exact .inr (h.finite_pos n s).1

theorem rate_regular (n : ℕ) (b : (Fin n → Fin 3) × Fin 3 × Pair) :
    EntryRegular P s fun x => jet C n (rateArray C B) (P.leaf s x) b := by
  refine jet_regular h (rateArray_smooth C B) ?_ (h.finite_pos n s).2.2
    (h.finite_pos (n + 1) s).2.2 b
  cases n with
  | zero => exact .inl ((slice_jet_zero 6 (rateArray C B) s).trans_lt (low_six s h).2.2)
  | succ n => exact .inr (h.finite_pos n s).2.2

/-- Positive words on `B` are words on `dB`. -/
theorem potential_regular (n : ℕ) (b : (Fin (n + 1) → Fin 3) × Fin 3 × Pair) :
    EntryRegular P s fun x => jet C (n + 1) (upper B.B) (P.leaf s x) b := by
  refine jet_regular h (potential_smooth B) (.inr ?_) ?_ ?_ b
  · rw [slice_jet_grad]
    cases n with
    | zero => exact (slice_jet_zero 2 (gradArray C B) s).trans_lt (h.potential_grad s)
    | succ n => exact (h.finite_pos n s).2.1
  · rw [slice_jet_grad]
    exact (h.finite_pos n s).2.1
  · rw [slice_jet_grad]
    exact (h.finite_pos (n + 1) s).2.1

end Cap

/-! ### The table -/

/-- An array without entries, for the row without a linear term. -/
def noArray {M : Type*} : M → Empty → ℝ := fun _ => Empty.elim

theorem entries_none {E K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N] (J : ModelWithCorners ℝ E K)
    (e : Fin 3 → ∀ p : N, TangentSpace J p) (p : ℕ) : entries J e p (noArray (M := N)) = ∅ :=
  range_eq_empty _

/-- **Lemma** `st:fd177-1:word-sources`. For `j ≥ 1` there is a budget `N` depending only on `j`
such that on every cap the arrays `ΔH` with `H = d^(j-1) A`, `d^(j-1) A₀`, `d^j B`, `d^(j-1) V` are
represented by `𝒬_j` and the entries of `d^j 𝐑`, of no array, of `d^(j+1) A` and of `d^j TA`. The
entries of the arrays `H` are in `L⁶` with first and second derivatives in `L²`. -/
theorem word_sources (j : ℕ) (hj : 1 ≤ j) : ∃ N : ℝ, 0 ≤ N ∧
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
      {η L CS CH : ℝ}, CapSetting P B η L CS CH → ∀ s : P.J,
      (Represented (capQuadratic P B s j ∪ capEntries P s j (curvatureField C)) N
          (capLap P s (jet C (j - 1) (spaceArray C))) ∧
        Represented (capQuadratic P B s j) N (capLap P s (jet C (j - 1) (timeArray C))) ∧
        Represented (capQuadratic P B s j ∪ capEntries P s (j + 1) (spaceArray C)) N
          (capLap P s (jet C j (upper B.B))) ∧
        Represented (capQuadratic P B s j ∪ capEntries P s j (spaceRate C)) N
          (capLap P s (jet C (j - 1) (rateArray C B)))) ∧
      (∀ b, EntryRegular P s fun x => jet C (j - 1) (spaceArray C) (P.leaf s x) b) ∧
      (∀ b, EntryRegular P s fun x => jet C (j - 1) (timeArray C) (P.leaf s x) b) ∧
      (∀ b, EntryRegular P s fun x => jet C j (upper B.B) (P.leaf s x) b) ∧
      ∀ b, EntryRegular P s fun x => jet C (j - 1) (rateArray C B) (P.leaf s x) b := by
  obtain ⟨n,rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1,by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨K₁,hK₁,h₁⟩ := commutator_combo.{u,v,w} n 1
  obtain ⟨K₂,hK₂,h₂⟩ := commutator_combo.{u,v,w} (n + 1) 0
  let N₁ : ℝ := Fintype.card ((Fin n → Fin 3) × Fin 3 × Pair) * (18 * 150 * 3 ^ n + K₁)
  let N₂ : ℝ := Fintype.card ((Fin n → Fin 3) × Unit × Pair) * (6 * 810 * 3 ^ n + K₁)
  let N₃ : ℝ := Fintype.card ((Fin (n + 1) → Fin 3) × Fin 3 × Pair) * (2 + K₂)
  let N₄ : ℝ := Fintype.card ((Fin n → Fin 3) × Fin 3 × Pair) * ((18 * 119 + 2) * 3 ^ n + K₁)
  have hN₁ : 0 ≤ N₁ := by positivity
  have hN₂ : 0 ≤ N₂ := by positivity
  have hN₃ : 0 ≤ N₃ := by positivity
  have hN₄ : 0 ≤ N₄ := by positivity
  refine ⟨N₁ + N₂ + N₃ + N₄,by positivity,?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C S Λ P B η L CS CH h s
  have hv := P.slab.vacuum
  have hc := P.slab.coulomb
  -- the linear and quadratic families on the cap
  have hcap {κ : Type} {Y : M → κ → ℝ} (hY : SmoothArray I Y) (m : ℕ) : (fun u => u ∘ P.leaf s) ''
      (slabQuadratic C B (n + 1) ∪ entries I (slabFrame C) m Y) =
        capQuadratic P B s (n + 1) ∪ capEntries P s m Y := by
    rw [image_union,← capQuadratic_eq,image_entries hY]
  refine ⟨⟨?_,?_,?_,?_⟩,space_regular s h n,time_regular s h n,potential_regular s h n,
    rate_regular s h n⟩
  · have hr := (row_represented (B := B) (n := n) (K := K₁) (U := spaceArray C)
      (curvature_smooth C)
      (fun b => ((lap_space_represented C hv hc).entry b).mono (spaceSource_subset C B) le_rfl)
      fun b W hW => h₁ (spaceArray_smooth C b)
        (fun S _ => products_first (space_entries (word_mem S b))) W hW).restrict (P.leaf s)
    rw [hcap (curvature_smooth C)] at hr
    rw [capLap_eq ((spaceArray_smooth C).jet n)]
    exact hr.mono Subset.rfl (by linarith only [hN₂,hN₃,hN₄])
  · have hr := (row_represented (B := B) (n := n) (K := K₁) (U := timeArray C)
      (Y := noArray) (fun b => b.elim)
      (fun b => ((lap_time_represented C B hv hc).entry b).mono
        ((temporalSource_subset C B).trans subset_union_right) le_rfl)
      fun b W hW => h₁ (timeArray_smooth C b)
        (fun S _ => products_first (time_entries (word_mem S b))) W hW).restrict (P.leaf s)
    rw [entries_none,union_empty,← capQuadratic_eq] at hr
    rw [capLap_eq ((timeArray_smooth C).jet n)]
    exact hr.mono Subset.rfl (by linarith only [hN₁,hN₃,hN₄])
  · have hr : Represented (slabQuadratic C B (n + 1) ∪
        entries I (slabFrame C) (n + 1 + 1) (spaceArray C)) N₃
          (lapField C (jet C (n + 1) (upper B.B))) := by
      refine .of_entries fun ⟨w,b⟩ => ?_
      have hl : (List.ofFn w).length = n + 1 := List.length_ofFn
      have hb := potential_smooth B b
      have hs₁ : Combo (entries I (slabFrame C) 1 (spaceArray C)) 2
          (C.lap fun q => upper B.B q b) := by
        rw [show (C.lap fun q => upper B.B q b) = _ from lowered_poisson h.poisson b.1 b.2]
        exact (curl_entry C (spaceArray_smooth C) b).neg
      have hs₂ := hs₁.dW (spaceArray_smooth C) (List.ofFn w)
      rw [hl,add_comm 1] at hs₂
      have hs₃ := h₂ (C := C) (B := B) hb (fun S hS => by
        have hw := word_mem (J := I) (e := slabFrame C) (U := upper B.B) S b
        obtain ⟨m,hm⟩ : ∃ m, S.length = m + 1 := ⟨S.length - 1,by omega⟩
        rw [hm,entries_grad] at hw
        rw [hm]
        exact products_first (grad_entries hw)) (List.ofFn w) hl
      have he : C.lap (dW C (List.ofFn w) fun q => upper B.B q b) =
          dW C (List.ofFn w) (C.lap fun q => upper B.B q b) + fun p =>
            C.lap (dW C (List.ofFn w) fun q => upper B.B q b) p -
              dW C (List.ofFn w) (C.lap fun q => upper B.B q b) p := funext fun p => by
        rw [Pi.add_apply]
        ring
      rw [lap_jet_entry,he]
      exact (hs₂.mono subset_union_right le_rfl).add (hs₃.mono subset_union_left le_rfl)
    have hr := hr.restrict (P.leaf s)
    rw [hcap (spaceArray_smooth C)] at hr
    rw [capLap_eq ((potential_smooth B).jet (n + 1))]
    exact hr.mono Subset.rfl (by linarith only [hN₁,hN₂,hN₄])
  · have hr := (row_represented (B := B) (n := n) (K := K₁) (U := rateArray C B)
      (k := 18 * 119 + 2) (spaceRate_smooth C) (fun b => by
        have hb₁ := ((potential_represented C B hv h.poisson).entry b).mono
          ((potentialSource_subset C B).trans
            (subset_union_right (s := entries I (slabFrame C) 1 (spaceRate C)))) le_rfl
        have hb₂ := (curl_entry C (spaceRate_smooth C) b).mono
          (S' := entries I (slabFrame C) 1 (spaceRate C) ∪ cubicSource C B)
          subset_union_left le_rfl
        have he : (C.lap fun q => rateArray C B q b) =
            -((fun p => -lapField C (rateArray C B) p b - curl C (spaceRate C) p b) +
              fun p => curl C (spaceRate C) p b) := funext fun p => by
          rw [Pi.neg_apply,Pi.add_apply]
          change lapField C (rateArray C B) p b = _
          ring
        rw [he]
        exact (hb₁.add hb₂).neg)
      fun b W hW => h₁ (rateArray_smooth C B b)
        (fun S _ => products_first (rate_entries (word_mem S b))) W hW).restrict (P.leaf s)
    rw [hcap (spaceRate_smooth C)] at hr
    rw [capLap_eq ((rateArray_smooth C B).jet n)]
    exact hr.mono Subset.rfl (by linarith only [hN₁,hN₂,hN₃])

end Curvature.Recovery.CapProducts
