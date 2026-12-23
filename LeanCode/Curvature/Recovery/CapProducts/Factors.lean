import Curvature.Recovery.CapProducts.Definition
import Curvature.Recovery.CapProducts.WordBounds
import Curvature.Recovery.Order.Weights

/-!
# Factors on one cap measured by the sizes of another cap

First part of Lemma `st:fd177-1:product-bounds`. A factor of weight `w` on the cap `s` has the five
bounds of the table in the statement, by the sizes `D_i` of a second cap `a`. The scalar Sobolev
lemma turns them into bounds in `L⁶`, `L³` and `L^∞` with the constant `4 C_S² M`. The index
balance of the text is stated for the extended sizes of a cap. The entries of the arrays
`d^q U` satisfy the five bounds when the norms of the jets of `U` are controlled.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery.CapProducts

open Balance (L_le_constant constant)
open Connection (Setting)
open DivCurl (arrayNorm)
open Green (covectorLength)
open Harmonic (X volumeMeasure)
open LeafHessian (length_continuous second_continuous)
open Sequence.InitialHierarchy (L one_le_L)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {η Λ₀ CS CH K : ℝ} {Y : ℝ≥0∞} {j w : ℕ} {s a : P.J}

theorem one_le_constant (j : ℕ) : 1 ≤ constant j := (one_le_L j).trans (L_le_constant j)

/-- The index balance on a cap: `∏ D_{i_ν} ≤ c_j^l D₀^(l-1) D_j` for indices with sum at most
`j`. -/
theorem cap_balance (h : CapSetting P B η Λ₀ CS CH) (hj : 1 ≤ j)
    (hf : P.slab.geometricSize η j a < ⊤) {l : ℕ} (hl : 1 ≤ l) (i : Fin l → ℕ) (hi : ∑ k, i k ≤ j) :
    ∏ k, P.slab.geometricSize η (i k) a ≤ ENNReal.ofReal (constant j ^ l) *
      P.slab.geometricSize η 0 a ^ (l - 1) * P.slab.geometricSize η j a := by
  let hg := C.spatial (P.slab.level a)
  let hk := IsometricPullback.regular_of_coarea _ (P.slab.leafForm_regular a)
  let d (r : ℕ) : ℝ≥0∞ := Sequence.InitialHierarchy.D hg hk η r
  have hf : d j < ⊤ := hf
  have hr (r : ℕ) (hr : r ≤ j) : d r ≠ ⊤ :=
    ((Sequence.InitialHierarchy.D_mono hg hk η hr).trans_lt hf).ne
  have h := leaf_balance hg hk (P.slab.complete a) h.positive hj hf i hi
  rw [show ((l:ℤ) - 1) = ((l - 1 : ℕ) : ℤ) by omega,zpow_natCast] at h
  have hij (k : Fin l) : i k ≤ j :=
    (Finset.single_le_sum (fun l _ => Nat.zero_le (i l)) (Finset.mem_univ k)).trans hi
  have hp : ∏ k, d (i k) ≠ ⊤ := ENNReal.prod_ne_top fun k _ => hr _ (hij k)
  change ∏ k, d (i k) ≤ ENNReal.ofReal (constant j ^ l) * d 0 ^ (l - 1) * d j
  have hc : 0 ≤ constant j := zero_le_one.trans (one_le_constant j)
  rw [← ENNReal.ofReal_toReal hp,ENNReal.toReal_prod,← ENNReal.ofReal_toReal hf.ne,
    ← ENNReal.ofReal_toReal (hr 0 (Nat.zero_le j)),← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (pow_nonneg hc _),← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hc _)
      (pow_nonneg ENNReal.toReal_nonneg _))]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg
    ENNReal.toReal_nonneg _)) ENNReal.toReal_nonneg
  exact pow_le_pow_left₀ (zero_le_one.trans (one_le_L j)) (L_le_constant j) l

/-- The bounds of a factor of weight `w` on the cap `s` by the sizes of the cap `a`. Only the rows
that apply to the weight are required. -/
structure FactorBounds (P : FramedProduct C 0 S Λ) (η K : ℝ) (Y : ℝ≥0∞) (j : ℕ) (s a : P.J)
    (w : ℕ) (z : X → ℝ) : Prop where
  low : w = 1 → eLpNorm z 6 (P.slab.leaves.measure s) ≤ ENNReal.ofReal (K * η)
  base : 2 ≤ w → eLpNorm z 2 (P.slab.leaves.measure s) ≤
    ENNReal.ofReal K * P.slab.geometricSize η (w - 2) a
  slope : w ≤ j → Recovery.slope (C.spatial (P.slab.level s)) 2 z ≤
    ENNReal.ofReal K * P.slab.geometricSize η (w - 1) a
  top : w = j + 1 → Recovery.slope (C.spatial (P.slab.level s)) 2 z ≤ Y
  second : w < j → eLpNorm (LeafHessian.second (spatialFrame C (P.slab.level s)) z) 2
    (P.slab.leaves.measure s) ≤ ENNReal.ofReal K * P.slab.geometricSize η w a

/-! ### Bounds in `L⁶`, `L³` and `L^∞` -/

namespace FactorBounds

variable {z : X → ℝ} (hb : FactorBounds P η K Y j s a w z) (hw : 1 ≤ w)
  (hz : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ z) (hf : P.slab.geometricSize η j a < ⊤)
include hb hw hz hf

theorem integrable (hj : w ≤ j + 1) : ∃ q : ℝ≥0∞, 1 ≤ q ∧ q < ⊤ ∧
    MemLp z q (volumeMeasure (C.spatial (P.slab.level s))) := by
  rcases Nat.lt_or_ge 1 w with h₂ | h₁
  · exact ⟨2,by norm_num,by norm_num,hz.continuous.aestronglyMeasurable,
      (hb.base h₂).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((geometricSize_mono η a (by omega : w - 2 ≤ j)).trans_lt hf))⟩
  · exact ⟨6,by norm_num,by norm_num,hz.continuous.aestronglyMeasurable,
      (hb.low (le_antisymm h₁ hw)).trans_lt ENNReal.ofReal_lt_top⟩

theorem slope_mem (hj : w ≤ j) : MemLp (covectorLength
    (inducedField 𝓘(ℝ,X) I (P.leaf s) g) (mvfderiv 𝓘(ℝ,X) z)) 2
      (volumeMeasure (C.spatial (P.slab.level s))) :=
  ⟨(length_continuous (C.spatial (P.slab.level s)) hz).aestronglyMeasurable,
    (hb.slope hj).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((geometricSize_mono η a (by omega : w - 1 ≤ j)).trans_lt hf))⟩

variable (h : CapSetting P B η Λ₀ CS CH) (hK : 1 ≤ K)
include h hK

/-- The bound in `L⁶` with the index `w-1`. -/
theorem six (hj : w ≤ j) : eLpNorm z 6 (P.slab.leaves.measure s) ≤
    ENNReal.ofReal (4 * CS ^ 2 * K) * P.slab.geometricSize η (w - 1) a := by
  have hS := h.one_le_S
  have hS₀ : 0 ≤ CS := zero_le_one.trans hS
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  rcases Nat.lt_or_ge 1 w with h₂ | h₁
  · refine ((leaf_word_bounds (h.scalar s) hS₀ hz (hb.integrable hw hz hf (by omega))
      (hb.slope_mem hw hz hf hj)).1.trans (mul_le_mul_right (hb.slope hj) _)).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul hS₀]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hK₀)) _
    nlinarith only [hS]
  · refine (hb.low (le_antisymm h₁ hw)).trans ?_
    rw [ENNReal.ofReal_mul hK₀]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hK₀
      (by nlinarith only [hS]))) (eta_le_geometricSize η _ a)

/-- The bound in `L³` with the index `w-1` for weights at least two. -/
theorem three (h₂ : 2 ≤ w) (hj : w ≤ j) : eLpNorm z 3 (P.slab.leaves.measure s) ≤
    ENNReal.ofReal (4 * CS ^ 2 * K) * P.slab.geometricSize η (w - 1) a := by
  have hS := h.one_le_S
  have hS₀ : 0 ≤ CS := zero_le_one.trans hS
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hhalf : (0:ℝ) ≤ 1/2 := by norm_num
  have hm : MemLp z 2 (volumeMeasure (C.spatial (P.slab.level s))) :=
    ⟨hz.continuous.aestronglyMeasurable,(hb.base h₂).trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top ((geometricSize_mono η a (by omega : w - 2 ≤ j)).trans_lt hf))⟩
  refine ((leaf_word_bounds (h.scalar s) hS₀ hz (hb.integrable hw hz hf (by omega))
    (hb.slope_mem hw hz hf hj)).2.1 hm).trans ?_
  have hbase : eLpNorm z 2 (P.slab.leaves.measure s) ≤
      ENNReal.ofReal K * P.slab.geometricSize η (w - 1) a :=
    (hb.base h₂).trans (mul_le_mul_right (geometricSize_mono η a (by omega)) _)
  calc _ ≤ ENNReal.ofReal (CS ^ (1/2:ℝ)) * ((ENNReal.ofReal K * P.slab.geometricSize η (w - 1) a) *
        (ENNReal.ofReal K * P.slab.geometricSize η (w - 1) a)) ^ (1/2:ℝ) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow (mul_le_mul' hbase (hb.slope hj)) hhalf) _
    _ = ENNReal.ofReal (CS ^ (1/2:ℝ) * K) * P.slab.geometricSize η (w - 1) a := by
        rw [← pow_two,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,ENNReal.ofReal_mul (by positivity)]
        norm_num
        ring
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hK₀)) _
        have hr : CS ^ (1/2:ℝ) ≤ CS := by
          simpa using Real.rpow_le_rpow_of_exponent_le hS (by norm_num : (1/2:ℝ) ≤ 1)
        nlinarith only [hS,hr]

/-- The supremum bound with the index `w` for weights below `j`. -/
theorem bounded (hj : w < j) : eLpNorm z ⊤ (P.slab.leaves.measure s) ≤
    ENNReal.ofReal (4 * CS ^ 2 * K) * P.slab.geometricSize η w a := by
  have hS₀ : 0 ≤ CS := zero_le_one.trans h.one_le_S
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hm : MemLp (LeafHessian.second (spatialFrame C (P.slab.level s)) z) 2
      (volumeMeasure (C.spatial (P.slab.level s))) :=
    ⟨(second_continuous _ (C.spatial (P.slab.level s)) hz).aestronglyMeasurable,
      (hb.second hj).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((geometricSize_mono η a hj.le).trans_lt hf))⟩
  refine ((leaf_word_bounds (h.scalar s) hS₀ hz (hb.integrable hw hz hf (by omega))
    (hb.slope_mem hw hz hf hj.le)).2.2 hm).trans ?_
  have hslope : Recovery.slope (C.spatial (P.slab.level s)) 2 z ≤
      ENNReal.ofReal K * P.slab.geometricSize η w a :=
    (hb.slope hj.le).trans (mul_le_mul_right (geometricSize_mono η a (by omega)) _)
  calc _ ≤ ENNReal.ofReal (CS ^ 2) * (ENNReal.ofReal K * P.slab.geometricSize η w a +
        3 * (ENNReal.ofReal K * P.slab.geometricSize η w a)) :=
        mul_le_mul_right (add_le_add hslope (mul_le_mul_right (hb.second hj) _)) _
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
          ENNReal.ofReal_ofNat]
        ring

/-- The bound in `L³` for the weight `j+1`. -/
theorem three_top (hj : 1 ≤ j) (he : w = j + 1) (hY : Y < ⊤) :
    eLpNorm z 3 (P.slab.leaves.measure s) ≤ ENNReal.ofReal (CS * K) *
      (P.slab.geometricSize η (j - 1) a * Y) ^ (1/2:ℝ) := by
  have hS := h.one_le_S
  have hS₀ : 0 ≤ CS := zero_le_one.trans hS
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hhalf : (0:ℝ) ≤ 1/2 := by norm_num
  have hbase := hb.base (by omega)
  rw [show w - 2 = j - 1 by omega] at hbase
  have hm : MemLp z 2 (volumeMeasure (C.spatial (P.slab.level s))) :=
    ⟨hz.continuous.aestronglyMeasurable,hbase.trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top ((geometricSize_mono η a (by omega : j - 1 ≤ j)).trans_lt hf))⟩
  have hd : MemLp (covectorLength (inducedField 𝓘(ℝ,X) I (P.leaf s) g) (mvfderiv 𝓘(ℝ,X) z)) 2
      (volumeMeasure (C.spatial (P.slab.level s))) :=
    ⟨(length_continuous (C.spatial (P.slab.level s)) hz).aestronglyMeasurable,
      (hb.top he).trans_lt hY⟩
  refine ((leaf_word_bounds (h.scalar s) hS₀ hz (hb.integrable hw hz hf he.le) hd).2.1 hm).trans ?_
  calc _ ≤ ENNReal.ofReal (CS ^ (1/2:ℝ)) *
        ((ENNReal.ofReal K * P.slab.geometricSize η (j - 1) a) * Y) ^ (1/2:ℝ) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow (mul_le_mul' hbase (hb.top he)) hhalf) _
    _ = ENNReal.ofReal (CS ^ (1/2:ℝ) * K ^ (1/2:ℝ)) *
        (P.slab.geometricSize η (j - 1) a * Y) ^ (1/2:ℝ) := by
        rw [mul_assoc (ENNReal.ofReal K),ENNReal.mul_rpow_of_nonneg _ _ hhalf,
          ENNReal.ofReal_rpow_of_nonneg hK₀ hhalf,ENNReal.ofReal_mul (by positivity),mul_assoc]
    _ ≤ _ := by
        have hr {x : ℝ} (hx : 1 ≤ x) : x ^ (1/2:ℝ) ≤ x := by
          simpa using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/2:ℝ) ≤ 1)
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul (hr hS) (hr hK) (by positivity) hS₀)) _

end FactorBounds

/-! ### Entries of jets -/

section Entries

variable {κ : Type*} [Fintype κ] {U : M → κ → ℝ} {q : ℕ} {z : X → ℝ}

/-- An entry of `d^q U` on a cap, its gradient and its second derivatives are bounded by the
arrays `d^q U`, `d^(q+1) U` and `d^(q+2) U`. -/
theorem entry_norms (hU : SmoothArray I U)
    (hz : z ∈ entries 𝓘(ℝ,X) (capFrame P s) q fun x => U (P.leaf s x)) :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ z ∧
    (∀ p, eLpNorm z p (P.slab.leaves.measure s) ≤ P.slab.leaves.slice p (jet C q U) s) ∧
    (∀ p, slope (C.spatial (P.slab.level s)) p z ≤ P.slab.leaves.slice p (jet C (q + 1) U) s) ∧
    ∀ p, eLpNorm (LeafHessian.second (spatialFrame C (P.slab.level s)) z) p
      (P.slab.leaves.measure s) ≤ P.slab.leaves.slice p (jet C (q + 2) U) s := by
  have hz' : z ∈ (fun u => u ∘ P.leaf s) '' entries I (slabFrame C) q U :=
    entries_restrict C (P.slab.level s) hU ▸ hz
  obtain ⟨_,⟨b,rfl⟩,rfl⟩ := hz'
  have hj := hU.jet (C := C) q
  have he : (fun x => frameJet I (slabFrame C) q U x b) ∘ P.leaf s =
      fun x => jet C q U (P.leaf s x) b := by
    rw [frameJet_slab]
    rfl
  simp only [he]
  refine ⟨leaf_entry_smooth (P.slab.level s) hj b,fun p => entry_norm_le C (P.slab.level s) _ b,
    fun p => ?_,fun p => ?_⟩
  · rw [slope_entry C (P.slab.level s) hj b]
    refine (level_entry_le C (P.slab.level s) (jet C q U) _ b).trans_eq ?_
    refine congrArg (fun u => eLpNorm u p (P.slab.leaves.measure s)) (funext fun x => ?_)
    exact (grad_jet C q _).trans (by rw [add_comm]; rfl)
  · have hs : LeafHessian.second (spatialFrame C (P.slab.level s))
        (fun x => jet C q U (P.leaf s x) b) =
        fun x => arrayNorm (jet C 2 (entryField (jet C q U) b) (P.leaf s x)) :=
      funext fun x => second_restrict C (P.slab.level s) (hj b) x
    rw [hs]
    refine (level_entry_le C (P.slab.level s) (jet C q U) _ b).trans_eq ?_
    refine congrArg (fun u => eLpNorm u p (P.slab.leaves.measure s)) (funext fun x => ?_)
    exact (jet_add C 2 q _).symm.trans (by rw [add_comm]; rfl)

/-- The five bounds for the entries of `d^q U`. The weight of the entries of `d^n U` is `n+1+c`. -/
theorem entry_factor (hU : SmoothArray I U) {c : ℕ}
    (h₆ : c = 0 → P.slab.leaves.slice 6 U s ≤ ENNReal.ofReal (K * η))
    (h₂ : ∀ n i, n + c = i + 1 → i < j → P.slab.leaves.slice 2 (jet C n U) s ≤
      ENNReal.ofReal K * P.slab.geometricSize η i s)
    (hY : ∀ n, n + c = j + 1 → P.slab.leaves.slice 2 (jet C n U) s ≤ Y)
    (hz : z ∈ entries 𝓘(ℝ,X) (capFrame P s) q fun x => U (P.leaf s x))
    (hw : w = q + 1 + c) (hj : w ≤ j + 1) : FactorBounds P η K Y j s s w z := by
  obtain ⟨-,h₀,h₁,h₃⟩ := entry_norms hU hz
  refine ⟨fun h => ?_,fun h => (h₀ 2).trans (h₂ q (w - 2) (by omega) (by omega)),
    fun h => (h₁ 2).trans (h₂ (q + 1) (w - 1) (by omega) (by omega)),
    fun h => (h₁ 2).trans (hY (q + 1) (by omega)),
    fun h => (h₃ 2).trans (h₂ (q + 2) w (by omega) h)⟩
  obtain rfl : q = 0 := by omega
  refine (h₀ 6).trans (Eq.trans_le ?_ (h₆ (by omega)))
  exact congrArg (fun u => eLpNorm u 6 (P.slab.leaves.measure s))
    (funext fun x => jet_zero C (P.leaf s x))

end Entries

end Curvature.Recovery.CapProducts
