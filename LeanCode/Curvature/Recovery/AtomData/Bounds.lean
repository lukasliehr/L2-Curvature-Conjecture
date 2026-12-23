import Curvature.Recovery.AtomData.EntryNorms

/-!
# The wave bounds for the arrays `d^j B`

For Lemma `st:fd179-1:atoms`. The bounds of `st:a25-short-atoms:wave` for the scalar entries of
`d^j B` are summed. At positive order the leaf norms at the left end are at most `√96` times the
graph size and the integrated sources at most `√48 𝓛_j`. At order zero the leaf norms are at most
`48 C_l η` and the bulk sources at most `√48 J_0 ≤ √48 C_l η²`. This gives the constants
`(48+√48) C_l C_wave` and `√96 C_j C_wave`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open CapProducts (graphSize)
open Connection (Setting)
open LowReference (whole)
open ProductSlab (gradLen)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M}
  {Φ : FaceFamily I g t} [MeasurableSpace M] [BorelSpace M] {K : ClosedCut P.J} {c η : ℝ}

/-- The bulk norm of the source of one word is at most the sum of those of its entries. -/
theorem source_split (j : ℕ) (w : Fin j → Fin 3) :
    (P.slab.over K).bulk (grad C (waveWord C (matrices B.B) (List.ofFn w))) ≤
      ∑ l, (P.slab.over K).bulk (single (gradLen C
        (C.box fun q => jet C j (matrices B.B) q (w,l)))) := by
  haveI := P.secondCountable
  have hm (l) : Measurable (gradLen C (C.box fun q => jet C j (matrices B.B) q (w,l))) :=
    (ProductSlab.gradLen_continuous C
      (Atoms.smooth_box C (((potential_smooth B).jet j) (w,l)))).measurable
  have he (p : M) : DivCurl.arrayNorm (grad C (waveWord C (matrices B.B) (List.ofFn w)) p) =
      DivCurl.arrayNorm fun l => gradLen C (C.box fun q => jet C j (matrices B.B) q (w,l)) p := by
    simp only [FramedSlab.source_entry]
    exact arrayNorm_split _
  have k := (array_entry_bounds (p := 2)
    (μ := (P.slab.slabVolume P.long).restrict (t ⁻¹' Icc K.left K.right))
    (U := fun p l => gradLen C (C.box fun q => jet C j (matrices B.B) q (w,l)) p) fun l =>
      (hm l).aestronglyMeasurable).2.1 one_le_two
  rw [P.slab.bulk_over P.long K (word_smooth B w).measurable,funext he]
  refine k.trans_eq (Finset.sum_congr rfl fun l _ => ?_)
  rw [P.slab.bulk_over P.long K (single_measurable (hm l)),← eLpNorm_norm fun p =>
    gradLen C (C.box fun q => jet C j (matrices B.B) q (w,l)) p]
  exact congrArg (eLpNorm · 2 _) (funext fun p => (single_length _ p).symm)

section Sums

variable {j : ℕ} {b : (Fin j → Fin 3) × Fin 3 × Fin 4 × Fin 4 → ℝ}
  (hb : ∀ a, P.slab.EntryBound P.long Φ K c (b a) fun q => jet C j (matrices B.B) q a)
include hb

/-- The sum of the bounds of the entries for both norms of the source. -/
theorem entries_sum : P.slab.sizeE P.long Φ K B j + P.slab.sizeS K B j +
        ∑ a, ENNReal.ofReal (b a) ≤
      ENNReal.ofReal c * (∑ a, P.slab.entryLeaf (fun q => jet C j (matrices B.B) q a) K.start +
        ENNReal.ofReal √48 * sourceIntegral P B j K) ∧
    P.slab.sizeE P.long Φ K B j + P.slab.sizeS K B j + ∑ a, ENNReal.ofReal (b a) ≤
      ENNReal.ofReal c * (∑ a, P.slab.entryLeaf (fun q => jet C j (matrices B.B) q a) K.start +
        ENNReal.ofReal √48 * (ENNReal.ofReal √(K.right - K.left) * P.slab.sizeJ K B j)) := by
  haveI := P.secondCountable
  have h₀ : P.slab.sizeE P.long Φ K B j + P.slab.sizeS K B j + ∑ a, ENNReal.ofReal (b a) ≤
      ∑ a, (P.slab.entryEnergy P.long Φ K (fun q => jet C j (matrices B.B) q a) +
        (P.slab.over K).mixed 2 7 (single (gradLen C fun q => jet C j (matrices B.B) q a)) +
          ENNReal.ofReal (b a)) := by
    simp only [Finset.sum_add_distrib]
    exact add_le_add_left (add_le_add (P.slab.energy_sum P.long Φ K j B)
      (P.slab.endpoint_sum K j B)) _
  have k (F : (Fin j → Fin 3) × Fin 3 × Fin 4 × Fin 4 → ℝ≥0∞) (T : ℝ≥0∞)
      (hF : ∀ a, F a ∈ P.slab.entrySources K fun q => jet C j (matrices B.B) q a)
      (hT : ∑ a, F a ≤ T) :
      P.slab.sizeE P.long Φ K B j + P.slab.sizeS K B j + ∑ a, ENNReal.ofReal (b a) ≤
        ENNReal.ofReal c *
          (∑ a, P.slab.entryLeaf (fun q => jet C j (matrices B.B) q a) K.start + T) := by
    refine h₀.trans ((Finset.sum_le_sum fun a _ => hb a _ (hF a)).trans ?_)
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    exact mul_le_mul_right (add_le_add_right hT _) _
  constructor
  · refine k (fun a => (P.slab.over K).mixed 1 2 (single (gradLen C
      (C.box fun q => jet C j (matrices B.B) q a)))) _ (fun a => .inr rfl) ?_
    rw [Fintype.sum_prod_type,sourceIntegral,Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => (P.slab.source_sums P.long K j B w).1
  · refine k (fun a => ENNReal.ofReal √(K.right - K.left) * (P.slab.over K).bulk (single (gradLen C
      (C.box fun q => jet C j (matrices B.B) q a)))) _ (fun a => .inl rfl) ?_
    rw [← Finset.mul_sum,mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [Fintype.sum_prod_type,FramedSlab.sizeJ,Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => (P.slab.source_sums P.long K j B w).2

/-- The bound of positive order with the constant `√96 C_j C_wave`. -/
theorem positive_order {a : ℝ} (ha : 1 ≤ a)
    (hg : graphSize P B j K.start ≤ ENNReal.ofReal a * P.slab.geometricSize η j K.start) :
    P.slab.sizeE P.long Φ K B j + P.slab.sizeS K B j + ∑ a, ENNReal.ofReal (b a) ≤
      ENNReal.ofReal (√96 * a * c) * (P.slab.sizeD K η j + sourceIntegral P B j K) := by
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have h₁ : ENNReal.ofReal √48 ≤ ENNReal.ofReal (√96 * a) := by
    refine ENNReal.ofReal_le_ofReal ?_
    exact (Real.sqrt_le_sqrt (by norm_num)).trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) ha)
  have h₂ : ∑ a, P.slab.entryLeaf (fun q => jet C j (matrices B.B) q a) K.start ≤
      ENNReal.ofReal (√96 * a) * P.slab.sizeD K η j := by
    refine (AtomData.graph_sum P B j K.start).trans ((mul_le_mul_right hg _).trans_eq ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rfl
  refine (entries_sum hb).1.trans ((mul_le_mul_right (add_le_add h₂
    (mul_le_mul_left h₁ _)) _).trans_eq ?_)
  rw [← mul_add,← mul_assoc,mul_comm (√96 * a) c,
    ENNReal.ofReal_mul' (p := c) (mul_nonneg (Real.sqrt_nonneg 96) ha₀)]

end Sums

/-- The bound of order zero with the constant `(48+√48) C_l C_wave`. -/
theorem zero_order {b : (Fin 0 → Fin 3) × Fin 3 × Fin 4 × Fin 4 → ℝ}
    (hb : ∀ a, P.slab.EntryBound P.long Φ K c (b a) fun q => jet C 0 (matrices B.B) q a) {a : ℝ}
    (hc : 0 ≤ c) (ha : 1 ≤ a) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hl : ∀ l, P.slab.entryLeaf (fun q => matrices B.B q l) K.start ≤ ENNReal.ofReal (a * η))
    (hJ : P.slab.sizeJ (whole P) B 0 ≤ ENNReal.ofReal (a * η ^ 2)) :
    P.slab.sizeE P.long Φ K B 0 + P.slab.sizeS K B 0 + ∑ a, ENNReal.ofReal (b a) ≤
      ENNReal.ofReal ((48 + √48) * a * c * η) := by
  haveI := P.secondCountable
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have h₁ : ∑ a, P.slab.entryLeaf (fun q => jet C 0 (matrices B.B) q a) K.start ≤
      ENNReal.ofReal (48 * (a * η)) := by
    rw [Fintype.sum_prod_type,Fintype.sum_unique]
    refine (Finset.sum_le_sum fun l _ => (le_of_eq ?_).trans (hl l)).trans_eq ?_
    · exact congrArg (P.slab.entryLeaf · K.start) (funext fun q => jet_apply C 0 q _ l)
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ENNReal.ofReal_mul (p := 48) (by norm_num)]
      simp only [Fintype.card_prod,Fintype.card_fin]
      norm_num
  have h₂ : √(K.right - K.left) ≤ 1 := by
    have h₀ := (K.subset (left_mem_Icc.mpr K.le)).1
    have h₃ := (K.subset (right_mem_Icc.mpr K.le)).2
    have h₄ := P.width
    exact Real.sqrt_le_one.mpr (by linarith)
  have h₅ : ENNReal.ofReal √(K.right - K.left) * P.slab.sizeJ K B 0 ≤
      ENNReal.ofReal (a * η) := by
    refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr h₂)).trans ?_
    refine (P.slab.sizeJ_nested P.long (K' := whole P) K.subset B 0).trans (hJ.trans ?_)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ ha₀)
    exact (pow_le_pow_of_le_one hη.le hη₁ one_le_two).trans_eq (pow_one η)
  refine (entries_sum hb).2.trans ((mul_le_mul_right (add_le_add h₁
    (mul_le_mul_right h₅ _)) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← ENNReal.ofReal_add (by positivity)
    (by positivity),← ENNReal.ofReal_mul hc]
  congr 1
  ring

end Curvature.Recovery
