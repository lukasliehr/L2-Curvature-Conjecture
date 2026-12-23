import Curvature.Recovery.CapWords.CutSize
import Curvature.Recovery.CapWords.Transfer
import Curvature.Recovery.Order.Quantities

/-!
# Geometric restart data in the old frame

Proposition `st:a25-cap-data:restart`. The constant `C_j` is `restartConstant j L C_S (K_0,…,K_j)`.
It is a function of these parameters alone, chosen before the slab, the size `η`, the cut `[a,b]`
and the constants `Λ`, `C_H` and `K_i` for `i > j`. The quantities `N_j` are the suprema
`FramedSlab.cutSize` over the closed cut with the independent entries, and are bounded by the
quantities `FramedSlab.sizeN` with the full matrices.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting Skew)
open Connection.Words (composite_append)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Harmonic (X)

/-! ### Independent and full entries -/

section Entries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {ι κ : Type*} [Fintype ι]

/-- The derivatives along any words of the independent entries are bounded by those of the full
matrices, by deleting terms of the square sum. -/
theorem words_upper_le {β : Type*} [Fintype β] (W : β → List (Fin 4)) {V : ι → M → Connection.Mat}
    (h : ∀ i p, Skew (V i p)) (p : M) :
    arrayNorm (words C W (upper V) p) ≤ arrayNorm (words C W (matrices V) p) := by
  have hs := words_upper C W h p
  have h₀ := arrayNorm_nonneg (words C W (upper V) p)
  refine (sq_le_sq₀ h₀ (arrayNorm_nonneg _)).mp ?_
  nlinarith only [hs,sq_nonneg (arrayNorm (words C W (upper V) p))]

theorem jet_time_words (r : ℕ) (U : M → κ → ℝ) : jet C r (time C U) =
    words C (fun w : Fin r → Fin 3 => (List.ofFn w).map Fin.succ ++ [0]) U := by
  funext p a
  change _ = Connection.Words.composite I C.e _ _ p
  rw [composite_append]
  rfl

/-- The jets of the independent entries and of their normal derivatives. -/
theorem jet_upper_le (r : ℕ) {V : ι → M → Connection.Mat} (h : ∀ i p, Skew (V i p)) (p : M) :
    arrayNorm (jet C r (upper V) p) ≤ arrayNorm (jet C r (matrices V) p) ∧
      arrayNorm (jet C r (time C (upper V)) p) ≤ arrayNorm (jet C r (time C (matrices V)) p) := by
  refine ⟨words_upper_le C _ h p,?_⟩
  rw [jet_time_words,jet_time_words]
  exact words_upper_le C _ h p

end Entries

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t}

section Cut

variable {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j) (K : ClosedCut J)

/-- A pointwise comparison of the lengths of two arrays at a cap of a cut. -/
theorem FramedSlab.cap_slice_le {κ κ' : Type*} [Fintype κ] [Fintype κ'] (U : M → κ → ℝ)
    (V : M → κ' → ℝ) (hU : ∀ p, arrayNorm (U p) ≤ arrayNorm (V p)) (s : K.interval) :
    h.leaves.slice 2 U (K.cap s) ≤ (h.over K).slice 2 V s :=
  eLpNorm_mono_real fun _ => (Real.norm_of_nonneg (arrayNorm_nonneg _)).trans_le (hU _)

/-- The quantity `N_m` with the independent entries is bounded by the one with the full arrays. -/
theorem FramedSlab.cutSize_le_sizeN (B : Cartan.Potential I M) (m : ℕ) :
    h.cutSize K B m ≤ h.sizeN K B m := by
  have hA (i : Fin 3) (p : M) : Skew (C.spatialA i p) := C.skew p _
  rw [FramedSlab.cutSize,FramedSlab.sizeN]
  refine Finset.sum_le_sum fun i _ => iSup_mono fun s => ?_
  have h₁ := h.cap_slice_le K (jet C i (curvatureField C)) (jet C i (curvatureField C))
    (fun _ => le_rfl) s
  have h₂ := h.cap_slice_le K (jet C (i + 1) (upper C.spatialA)) (jet C (i + 1) (spatialField C))
    (fun p => (jet_upper_le C (i + 1) hA p).1) s
  have h₃ := h.cap_slice_le K (jet C i (time C (upper C.spatialA)))
    (jet C i (time C (spatialField C))) (fun p => (jet_upper_le C i hA p).2) s
  have h₄ := h.cap_slice_le K (jet C (i + 2) (upper B.B)) (jet C (i + 2) (matrices B.B))
    (fun p => (jet_upper_le C (i + 2) B.skew p).1) s
  have h₅ := h.cap_slice_le K (jet C (i + 1) (time C (upper B.B)))
    (jet C (i + 1) (time C (matrices B.B))) (fun p => (jet_upper_le C (i + 1) B.skew p).2) s
  exact add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅

end Cut

namespace CapWords

/-! ### The proposition -/

/-- The constant `C_j`. It depends only on `j`, `L`, `C_S` and `K_0,…,K_j`. -/
def restartConstant (j : ℕ) (L CS : ℝ) (k : Fin (j + 1) → ℝ) : ℝ :=
  transferConstant j L CS (L + ∑ i, k i)

theorem restartConstant_zero (L CS : ℝ) (k : Fin (0 + 1) → ℝ) :
    restartConstant 0 L CS k = baseConstant L := by
  rw [restartConstant,transferConstant,Finset.sum_range_zero,add_zero]

theorem one_le_restartConstant (j : ℕ) {L CS : ℝ} {k : Fin (j + 1) → ℝ} (hL : 1 ≤ L)
    (hS : 1 ≤ CS) (hk : ∀ i, 0 ≤ k i) : 1 ≤ restartConstant j L CS k :=
  one_le_transferConstant j hS (hL.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    hk i)))

variable {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M} {η L CS CH : ℝ}

/-- **Proposition** `st:a25-cap-data:restart`. On every cap `s` of a closed cut `[a,b]`, which can
be a single cap, all sizes `D_j(s)` are finite without a bound on the quantities `N_j`, and
`D_0(s) ≤ C₀ η`. If `N_j ≤ K_j D_j(a)` for `j ≤ m`, then `D_j(s) ≤ C_j D_j(a)` for all `s ∈ [a,b]`
and `j ≤ m`, where `C_j` depends only on `j`, `L`, `C_S` and `K_0,…,K_j`. -/
theorem cap_restart (m : ℕ) (k : ℕ → ℝ) (hk : ∀ i ≤ m, 1 ≤ k i) (h : CapSetting P B η L CS CH)
    (K : ClosedCut P.J) :
    (∀ (s : K.interval) (j : ℕ), P.slab.geometricSize η j (K.cap s) < ⊤) ∧
    (∀ s : K.interval, P.slab.geometricSize η 0 (K.cap s) ≤
      ENNReal.ofReal (restartConstant 0 L CS (fun i => k i) * η)) ∧
    ((∀ j ≤ m, P.slab.cutSize K B j ≤
        ENNReal.ofReal (k j) * P.slab.geometricSize η j K.start) →
      ∀ (s : K.interval), ∀ j ≤ m, P.slab.geometricSize η j (K.cap s) ≤
        ENNReal.ofReal (restartConstant j L CS fun i => k i) *
          P.slab.geometricSize η j K.start) := by
  refine ⟨fun s j => geometricSize_lt_top h _ j,fun s => ?_,fun hN s j hj => ?_⟩
  · rw [restartConstant_zero]
    exact base_size h _
  have hk₀ (i : Fin (j + 1)) : 0 ≤ k i := zero_le_one.trans (hk i (by omega))
  have hL : 0 ≤ L := zero_le_one.trans h.one_le
  refine size_transfer h j (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hk₀ i))
    fun r hr => ?_
  have hr' : k r ≤ L + ∑ i : Fin (j + 1), k i :=
    (Finset.single_le_sum (f := fun i : Fin (j + 1) => k i) (fun i _ => hk₀ i)
      (Finset.mem_univ ⟨r,by omega⟩)).trans (le_add_of_nonneg_left hL)
  have hs := (hN r (hr.trans hj)).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hr') _)
  have hc := P.slab.slice_le_cutSize K B (le_refl r) s
  exact ⟨hc.1.trans hs,hc.2.trans hs⟩

end CapWords

end Curvature.Recovery
