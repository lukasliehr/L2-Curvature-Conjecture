import Curvature.Recovery.Budgets.CapDomains
import Curvature.Recovery.Budgets.ReferenceBudgets

/-!
# The numerical orders on the normalized member

Step 3 of `st:a21-terminal-packet:actual`. On a reference product with the low estimates and the
intrinsic budgets, the two sums of `terminal:bounds` of the order `p ≥ 1` are at most a constant
times `D_p(0)` on every leaf, also at both caps. The norms in `L⁶` follow from the scalar Sobolev
inequality on each entry. The entries are in `L²` on every leaf and their differentials are the
entries of the next order. At order zero the low estimates give a numerical multiple of `U₀m`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Terminal.UnitBounds

open Connection (Setting)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_sq)
open Harmonic (X)
open LowReference (LowEstimates whole)
open Recovery (FramedProduct SmoothArray connectionField fields_smooth full full_sq grad grad_jet
  jet jetError jetError_smooth jet_one jet_zero level_sobolev spatialField temporalField time)
open Recovery.Budgets (EntryFamilies IntrinsicBudgets PrefixConstants PrefixDatum)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-! ### The connection matrices of all four directions -/

section Split

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} (C : Connection.Setting I g t)

/-- `|d^n 𝒜| ≤ |d^n A₀| + |d^n A|`. -/
theorem connection_length (n : ℕ) (p : M) : arrayNorm (jet C n (connectionField C) p) ≤
    arrayNorm (jet C n (temporalField C) p) + arrayNorm (jet C n (spatialField C) p) := by
  have h : arrayNorm (jet C n (connectionField C) p) ^ 2 =
      arrayNorm (jet C n (temporalField C) p) ^ 2 +
        arrayNorm (jet C n (spatialField C) p) ^ 2 := by
    simp only [arrayNorm_sq]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine (Fintype.sum_prod_type fun b : Fin 4 × Fin 4 × Fin 4 =>
      jet C n (connectionField C) p (w,b) ^ 2).trans ((Fin.sum_univ_succ _).trans ?_)
    refine congrArg₂ (· + ·) ?_ (Fintype.sum_prod_type fun b : Fin 3 × Fin 4 × Fin 4 =>
      jet C n (spatialField C) p (w,b) ^ 2).symm
    exact ((Fintype.sum_prod_type fun b : Unit × Fin 4 × Fin 4 =>
      jet C n (temporalField C) p (w,b) ^ 2).trans (Fintype.sum_unique _)).symm
  refine le_of_sq_le_sq ?_ (add_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))
  rw [h,add_sq]
  linarith [mul_nonneg (arrayNorm_nonneg (jet C n (temporalField C) p))
    (arrayNorm_nonneg (jet C n (spatialField C) p))]

end Split

/-! ### Leaf norms -/

section Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {C : Connection.Setting I g t}
  {a b Λ : ℝ} (P : FramedProduct C a b Λ) {κ : Type*} [Fintype κ] {U : M → κ → ℝ}

theorem slice_congr_length {κ' : Type*} [Fintype κ'] {V : M → κ' → ℝ}
    (h : ∀ p, arrayNorm (U p) = arrayNorm (V p)) (q : ℝ≥0∞) (s : P.J) :
    P.slab.leaves.slice q U s = P.slab.leaves.slice q V s :=
  congrArg (fun f => eLpNorm f q (P.slab.leaves.measure s)) (funext fun x => h (P.leaf s x))

theorem slice_grad_jet (n : ℕ) (q : ℝ≥0∞) (s : P.J) :
    P.slab.leaves.slice q (grad C (jet C n U)) s = P.slab.leaves.slice q (jet C (n + 1) U) s :=
  slice_congr_length P (fun p => (grad_jet C n p).trans (by rw [add_comm])) q s

theorem leaf_measurable (hU : SmoothArray I U) (s : P.J) :
    AEStronglyMeasurable (fun x => arrayNorm (U (P.leaf s x))) (P.slab.leaves.measure s) :=
  (Recovery.level_measurable (P.slab.level s).smooth.continuous hU).aestronglyMeasurable

theorem slice_connection (n : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q) (s : P.J) :
    P.slab.leaves.slice q (jet C n (connectionField C)) s ≤
      P.slab.leaves.slice q (jet C n (temporalField C)) s +
        P.slab.leaves.slice q (jet C n (spatialField C)) s := by
  have h₁ := leaf_measurable P ((fields_smooth C).2.1.jet (C := C) n) s
  have h₂ := leaf_measurable P ((fields_smooth C).1.jet (C := C) n) s
  refine le_trans ?_ (eLpNorm_add_le h₁ h₂ hq)
  refine eLpNorm_mono_real (g := fun x => arrayNorm (jet C n (temporalField C) (P.leaf s x)) +
    arrayNorm (jet C n (spatialField C) (P.leaf s x))) fun x => ?_
  rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
  exact connection_length C n (P.leaf s x)

/-- (LB2) of field (c) for the entries of an array in `L²` on a leaf. -/
theorem slice_embedding {B : Cartan.Potential I M} {Φ : Recovery.FaceFamily I g t}
    {P : FramedProduct C 0 b 2} {K η : ℝ} (low : LowEstimates P B Φ K η) (hU : SmoothArray I U)
    (s : P.J) (h₀ : P.slab.leaves.slice 2 U s < ⊤) (h₁ : P.slab.leaves.slice 2 (grad C U) s < ⊤) :
    P.slab.leaves.slice 6 U s ≤
      (Fintype.card κ : ℝ≥0∞) * (ENNReal.ofReal K * P.slab.leaves.slice 2 (grad C U) s) :=
  level_sobolev C (P.slab.level s) hU (low.leaf s).sobolev (.inl ⟨rfl,rfl⟩)
    ⟨2,one_le_two,ENNReal.ofNat_lt_top,h₀⟩ h₁

end Leaf

/-! ### Order zero -/

section Zero

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ} {C : Connection.Setting I g t}
  {b : ℝ} {P : FramedProduct C 0 b 2} {B : Cartan.Potential I M} {Φ : Recovery.FaceFamily I g t}
  {K η : ℝ}

theorem slice_time_le (U : M → Fin 3 × Fin 4 × Fin 4 → ℝ) (q : ℝ≥0∞) (s : P.J) :
    P.slab.leaves.slice q (time C U) s ≤ P.slab.leaves.slice q (full C U) s :=
  eLpNorm_mono_real fun x => by
    rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
    refine le_of_sq_le_sq ?_ (arrayNorm_nonneg _)
    rw [full_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem slice_grad_le (U : M → Fin 3 × Fin 4 × Fin 4 → ℝ) (q : ℝ≥0∞) (s : P.J) :
    P.slab.leaves.slice q (grad C U) s ≤ P.slab.leaves.slice q (full C U) s :=
  eLpNorm_mono_real fun x => by
    rw [Real.norm_of_nonneg (arrayNorm_nonneg _)]
    refine le_of_sq_le_sq ?_ (arrayNorm_nonneg _)
    rw [full_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- Field (a) of the low estimates controls `‖𝒜‖₆`, `‖d𝒜‖₂` and `‖TA‖₂` on every leaf. -/
theorem primary_zero (low : LowEstimates P B Φ K η) (s : P.J) :
    P.slab.leaves.slice 6 (jet C 0 (connectionField C)) s +
      P.slab.leaves.slice 2 (jet C (0 + 1) (connectionField C)) s +
      P.slab.leaves.slice 2 (jet C 0 (time C (spatialField C))) s ≤
        ENNReal.ofReal (4 * K) * ENNReal.ofReal η := by
  have hK : 0 ≤ K := zero_le_one.trans low.one_le
  have hs : ENNReal.ofReal (K * η ^ 2) ≤ ENNReal.ofReal (K * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one low.positive.le low.small two_ne_zero) hK)
  have h := low.product.leaf s
  have h₁ : P.slab.leaves.slice 2 (full C (spatialField C)) s ≤ ENNReal.ofReal (K * η) :=
    le_trans (by simp only [add_assoc]; exact le_add_left (le_add_left (le_add_left (le_add_left
      (le_add_left le_self_add))))) h
  have h₂ : P.slab.leaves.meet (connectionField C) [4,6] s ≤ ENNReal.ofReal (K * η) :=
    le_trans (by simp only [add_assoc]; exact le_add_left (le_add_left (le_add_left (le_add_left
      (le_add_left (le_add_left le_self_add)))))) h
  have h₃ : P.slab.leaves.meet (grad C (temporalField C)) [2,3] s ≤ ENNReal.ofReal (K * η) :=
    (le_trans (le_add_right (le_add_left le_rfl)) (low.product.temporal s)).trans hs
  have k₁ : P.slab.leaves.slice 6 (jet C 0 (connectionField C)) s ≤ ENNReal.ofReal (K * η) :=
    (slice_congr_length P (jet_zero C) 6 s).trans_le
      ((P.slab.leaves.slice_le_meet (by simp) s).trans h₂)
  have k₂ : P.slab.leaves.slice 2 (jet C 0 (time C (spatialField C))) s ≤
      ENNReal.ofReal (K * η) :=
    (slice_congr_length P (jet_zero C) 2 s).trans_le ((slice_time_le _ 2 s).trans h₁)
  have k₃ : P.slab.leaves.slice 2 (jet C (0 + 1) (temporalField C)) s ≤ ENNReal.ofReal (K * η) :=
    (slice_congr_length P (jet_one C) 2 s).trans_le
      ((P.slab.leaves.slice_le_meet (by simp) s).trans h₃)
  have k₄ : P.slab.leaves.slice 2 (jet C (0 + 1) (spatialField C)) s ≤ ENNReal.ofReal (K * η) :=
    (slice_congr_length P (jet_one C) 2 s).trans_le ((slice_grad_le _ 2 s).trans h₁)
  refine (add_le_add (add_le_add k₁ ((slice_connection P (0 + 1) one_le_two s).trans
    (add_le_add k₃ k₄))) k₂).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_mul hK,ENNReal.ofReal_ofNat]
  ring

end Zero

/-! ### Positive orders -/

section Positive

universe u

/-- The number of entries of the arrays of the order n. -/
def entryCount (n : ℕ) : ℝ := 64 * 3 ^ n

theorem entryCount_nonneg (n : ℕ) : 0 ≤ entryCount n := by
  unfold entryCount
  positivity

theorem card_connection (n : ℕ) :
    (Fintype.card ((Fin n → Fin 3) × Fin 4 × Fin 4 × Fin 4) : ℝ≥0∞) =
      ENNReal.ofReal (entryCount n) := by
  rw [entryCount,← ENNReal.ofReal_natCast]
  congr 1
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  push_cast
  ring

theorem card_rate (n : ℕ) :
    (Fintype.card ((Fin (n - 1) → Fin 3) × Fin 3 × Fin 4 × Fin 4) : ℝ≥0∞) ≤
      ENNReal.ofReal (entryCount n) := by
  rw [entryCount,← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  push_cast
  have h : (3:ℝ) ^ (n - 1) ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
  have h₀ : (0:ℝ) ≤ 3 ^ (n - 1) := by positivity
  linarith

/-- The constant of the order n for the leaf constant K and the budget constant c. -/
def orderConstant (K c : ℝ) (n : ℕ) : ℝ := (3 + 2 * (entryCount n * K)) * c

variable {κ : PrefixConstants} {S : ℝ} {D : PrefixDatum.{u} κ S} {E : EntryFamilies D} {C : ℝ}
  {Cm : ℕ → ℝ} {K : ℝ}

/-- `D_n(0)` on the whole product at the size `m = Mε`. -/
abbrev leftSize (D : PrefixDatum.{u} κ S) (n : ℕ) : ℝ≥0∞ :=
  D.framed.slab.sizeD (whole D.framed) (κ.M * D.ε) n

/-- The estimates of the order `n ≥ 1` on every leaf of the whole product. -/
theorem order_leaf (h : IntrinsicBudgets E C Cm) {n : ℕ} (hn : 1 ≤ n) (hC : 0 ≤ Cm n)
    (s : D.framed.J) :
    let T := ENNReal.ofReal (Cm n) * leftSize D n
    D.framed.slab.leaves.slice 2 (jet D.jet.euclidean (n + 1) (spatialField D.jet.euclidean)) s ≤
      T ∧
    D.framed.slab.leaves.slice 2
      (jet D.jet.euclidean n (time D.jet.euclidean (spatialField D.jet.euclidean))) s ≤ T ∧
    D.framed.slab.leaves.slice 2 (jet D.jet.euclidean (n + 1) (temporalField D.jet.euclidean)) s ≤
      T ∧
    D.framed.slab.leaves.slice 3 (jet D.jet.euclidean (n + 1) (temporalField D.jet.euclidean)) s ≤
      T ∧
    D.framed.slab.leaves.slice 3
      (grad D.jet.euclidean (jetError D.jet.euclidean D.entries.B n)) s ≤ T ∧
    D.framed.slab.leaves.slice 3
      (time D.jet.euclidean (jetError D.jet.euclidean D.entries.B n)) s ≤ T := by
  intro T
  have hK : (whole D.framed).left < (whole D.framed).right := D.framed.lt
  have o := h.orders n hn (whole D.framed) hK
  let s' : (whole D.framed).interval := ⟨s.val,s.property⟩
  have hN : D.framed.slab.sizeN (whole D.framed) D.entries n ≤ T :=
    le_trans (by simp only [add_assoc]; exact le_self_add) o.fields
  have hη : ENNReal.ofReal (Cm n * (κ.M * D.ε)) * leftSize D n ≤ T :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hC D.size_le)) _
  have hX : D.framed.slab.sizeX (whole D.framed) D.entries n ≤ T :=
    (le_trans (le_add_right (le_add_left le_rfl)) o.forcing).trans hη
  have hY : D.framed.slab.sizeY (whole D.framed) D.entries n ≤ T :=
    (le_trans (le_add_left le_rfl) o.forcing).trans hη
  have hl := D.framed.slab.slice_le_sizeN (K := whole D.framed) (B := D.entries) (le_refl n) s'
  have hE := jetError_smooth D.jet.euclidean D.entries.smooth n
  have ht := (fields_smooth D.jet.euclidean).2.1.jet (C := D.jet.euclidean) (n + 1)
  have hR : (D.framed.slab.over (whole D.framed)).mixedMeet
      (jet D.jet.euclidean 1 (jetError D.jet.euclidean D.entries.B n)) ⊤ [2,3] ≤ T :=
    le_trans (le_add_right (le_add_right le_self_add)) hX
  have hA : (D.framed.slab.over (whole D.framed)).mixedMeet
      (jet D.jet.euclidean (n + 1) (temporalField D.jet.euclidean)) ⊤ [2,3] ≤ T :=
    le_trans (le_add_right (le_add_left le_rfl)) hX
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact le_trans (le_add_right (le_add_right (le_add_right (le_add_left le_rfl))))
      (hl.trans hN)
  · exact le_trans (le_add_right (le_add_right (le_add_left le_rfl))) (hl.trans hN)
  · exact (D.framed.slab.slice_le_top D.framed.chart (whole D.framed) hK ht.continuous one_le_two
      (by simp) s').trans hA
  · exact (D.framed.slab.slice_le_top D.framed.chart (whole D.framed) hK ht.continuous
      (by norm_num) (by simp) s').trans hA
  · exact (slice_congr_length D.framed (fun p => (jet_one D.jet.euclidean p).symm) 3 s).trans_le
      ((D.framed.slab.slice_le_top D.framed.chart (whole D.framed) hK (hE.jet 1).continuous
        (by norm_num) (by simp) s').trans hR)
  · refine ((D.framed.slab.over (whole D.framed)).slice_le_sup 3 _ s').trans ?_
    rw [← D.framed.slab.mixed_top D.framed.chart (whole D.framed) hK hE.time.continuous
      (by norm_num)]
    exact le_trans (le_add_right le_self_add) hY

variable (low : LowEstimates D.framed D.entries D.faces K (κ.M * D.ε))
include low

/-- `‖d^n 𝒜‖₆ + ‖d^(n+1) 𝒜‖₂ + ‖d^n(TA)‖₂` on every leaf. -/
theorem primary_positive (h : IntrinsicBudgets E C Cm) {n : ℕ} (hn : 1 ≤ n) (hC : 0 ≤ Cm n)
    (s : D.framed.J) :
    D.framed.slab.leaves.slice 6 (jet D.jet.euclidean n (connectionField D.jet.euclidean)) s +
      D.framed.slab.leaves.slice 2
        (jet D.jet.euclidean (n + 1) (connectionField D.jet.euclidean)) s +
      D.framed.slab.leaves.slice 2
        (jet D.jet.euclidean n (time D.jet.euclidean (spatialField D.jet.euclidean))) s ≤
      ENNReal.ofReal (orderConstant K (Cm n) n) * leftSize D n := by
  have hK : 0 ≤ K := zero_le_one.trans low.one_le
  obtain ⟨h₁,h₂,h₃,-⟩ := order_leaf h hn hC s
  set T := ENNReal.ofReal (Cm n) * leftSize D n with hT
  have hc := (slice_connection D.framed (n + 1) one_le_two s).trans (add_le_add h₃ h₁)
  have ha := (fields_smooth D.jet.euclidean).2.2.1.jet (C := D.jet.euclidean) n
  have hf : D.framed.slab.leaves.slice 2
      (jet D.jet.euclidean n (connectionField D.jet.euclidean)) s < ⊤ := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (slice_connection D.framed (k + 1) one_le_two s).trans_lt (ENNReal.add_lt_top.mpr
      ⟨D.slice_lt_top (D.jet.temporal_array.jet k) s,
        D.slice_lt_top (D.jet.spatial_array.jet (k + 1)) s⟩)
  have hg : D.framed.slab.leaves.slice 2 (grad D.jet.euclidean
      (jet D.jet.euclidean n (connectionField D.jet.euclidean))) s < ⊤ := by
    rw [slice_grad_jet]
    exact (slice_connection D.framed (n + 1) one_le_two s).trans_lt (ENNReal.add_lt_top.mpr
      ⟨D.slice_lt_top (D.jet.temporal_array.jet n) s,
        D.slice_lt_top (D.jet.spatial_array.jet (n + 1)) s⟩)
  have h₆ := slice_embedding low ha s hf hg
  rw [slice_grad_jet,card_connection] at h₆
  refine (add_le_add (add_le_add (h₆.trans (mul_le_mul_right (mul_le_mul_right hc _) _)) hc)
    h₂).trans_eq ?_
  rw [orderConstant,ENNReal.ofReal_mul (by have := entryCount_nonneg n; positivity),
    ENNReal.ofReal_add (by norm_num) (by have := entryCount_nonneg n; positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul (entryCount_nonneg n),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,mul_assoc _ (ENNReal.ofReal (Cm n)),← hT]
  ring

/-- `‖dE_n‖₃ + ‖TE_n‖₃ + ‖d^(n+1) A₀‖₃ + ‖d^(n-1)(TA)‖₆` on every leaf. -/
theorem secondary_positive (h : IntrinsicBudgets E C Cm) {n : ℕ} (hn : 1 ≤ n) (hC : 0 ≤ Cm n)
    (s : D.framed.J) :
    D.framed.slab.leaves.slice 3
        (grad D.jet.euclidean (jetError D.jet.euclidean D.entries.B n)) s +
      D.framed.slab.leaves.slice 3
        (time D.jet.euclidean (jetError D.jet.euclidean D.entries.B n)) s +
      D.framed.slab.leaves.slice 3
        (jet D.jet.euclidean (n + 1) (temporalField D.jet.euclidean)) s +
      D.framed.slab.leaves.slice 6
        (jet D.jet.euclidean (n - 1) (time D.jet.euclidean (spatialField D.jet.euclidean))) s ≤
      ENNReal.ofReal (orderConstant K (Cm n) n) * leftSize D n := by
  have hK : 0 ≤ K := zero_le_one.trans low.one_le
  obtain ⟨-,h₂,-,h₄,h₅,h₆⟩ := order_leaf h hn hC s
  set T := ENNReal.ofReal (Cm n) * leftSize D n with hT
  have ha := ((fields_smooth D.jet.euclidean).1.time (C := D.jet.euclidean)).jet
    (C := D.jet.euclidean) (n - 1)
  have he : D.framed.slab.leaves.slice 2 (grad D.jet.euclidean (jet D.jet.euclidean (n - 1)
      (time D.jet.euclidean (spatialField D.jet.euclidean)))) s =
      D.framed.slab.leaves.slice 2 (jet D.jet.euclidean n
        (time D.jet.euclidean (spatialField D.jet.euclidean))) s := by
    rw [slice_grad_jet,Nat.sub_add_cancel hn]
  have h₇ := slice_embedding low ha s (D.slice_lt_top (D.jet.spatial_array.time.jet (n - 1)) s)
    (he.trans_lt (D.slice_lt_top (D.jet.spatial_array.time.jet n) s))
  rw [he] at h₇
  refine (add_le_add (add_le_add (add_le_add h₅ h₆) h₄)
    (h₇.trans (mul_le_mul' (card_rate n) (mul_le_mul_right h₂ _)))).trans ?_
  rw [orderConstant,ENNReal.ofReal_mul (by have := entryCount_nonneg n; positivity),
    ENNReal.ofReal_add (by norm_num) (by have := entryCount_nonneg n; positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul (entryCount_nonneg n),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,mul_assoc _ (ENNReal.ofReal (Cm n)),← hT]
  refine le_trans (le_self_add (b := ENNReal.ofReal (entryCount n) * (ENNReal.ofReal K * T)))
    (le_of_eq ?_)
  ring

end Positive

end Curvature.Terminal.UnitBounds
