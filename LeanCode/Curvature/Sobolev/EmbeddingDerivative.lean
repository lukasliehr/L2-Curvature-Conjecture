import Curvature.Sobolev.Embedding
import Curvature.Sobolev.IntegerOrder

/-!
# Differentiating the absolute inverse Fourier integral

`sc:fourier:embedding` (b). A derivative loses exactly its total order
in the Fourier weight. The estimates use the factor `2π` in each symbol
and give the same coefficient for all derivatives through order `k`.
-/

noncomputable section

open MeasureTheory FourierTransform VectorFourier Filter
open scoped ENNReal Real Topology ContDiff

namespace Curvature.Sobolev

variable {s : ℝ} {d k n : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem norm_le_weight (ξ : Domain d) : ‖ξ‖ ≤ weight ξ := by
  apply le_of_sq_le_sq _ (weight_pos ξ).le
  rw [weight_sq]
  have h : 1 ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
  exact (le_mul_of_one_le_left (sq_nonneg ‖ξ‖) h).trans (le_add_of_nonneg_left zero_le_one)

theorem weight_shift (s : ℝ) (n : ℕ) (ξ : Domain d) :
    weight ξ ^ (s - n) * weight ξ ^ n = weight ξ ^ s := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (weight_pos ξ), sub_add_cancel]

theorem multiSymbol_neg (α : MultiIndex d) (ξ : Domain d) :
    multiSymbol α (-ξ) = starRingEnd ℂ (multiSymbol α ξ) := by
  simp [multiSymbol, map_prod, map_ofNat]

/-- Evaluation of the full symbol on a list of directions. -/
theorem inverse_symbol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : Domain d → E) (ξ : Domain d) (v : Fin n → Domain d) :
    fourierPowSMulRight (-innerSL ℝ) h ξ n v =
      symbol (List.ofFn v) ξ • h ξ := by
  rw [fourierPowSMulRight_apply, ← Complex.coe_smul, ← mul_smul,
    symbol, List.map_ofFn, List.prod_ofFn]
  congr 1
  have he : (-(2 * π * Complex.I)) ^ n = ∏ _i : Fin n, -(2 * π * Complex.I) := by simp
  rw [Complex.ofReal_prod, he]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp; rfl

namespace Hs
variable [InnerProductSpace ℂ E]

theorem integrated_moment (hs : (k : ℝ) + d / 2 < s) (f : Hs s d E)
    (n : ℕ) (hn : n ≤ k) :
    Integrable fun ξ ↦ ‖ξ‖ ^ n * ‖f.frequency ξ‖ := by
  have ht : (d : ℝ) / 2 < s - n := by linarith [show (n : ℝ) ≤ k by exact_mod_cast hn]
  have hm := (((continuous_norm (E := Domain d)).pow n).aestronglyMeasurable
    (μ := volume)).mul f.measurable_frequency.norm
  apply (weighted_l1 (h := fun ξ ↦ ‖ξ‖ ^ n * ‖f.frequency ξ‖) ht ?_).1
  refine f.memLp_weighted.mono
    ((weight_pow_growth (s - n)).1.continuous.aestronglyMeasurable.smul hm) ?_
  filter_upwards with ξ
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) _).le,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖ξ‖ ^ n * ‖f.frequency ξ‖),
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) _).le, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_weight ξ) n)
    (Real.rpow_pos_of_pos (weight_pos ξ) _).le).trans_eq (weight_shift s n ξ)

theorem representative_contDiff (hs : (k : ℝ) + d / 2 < s) (f : Hs s d E) :
    ContDiff ℝ k f.representative := by
  exact VectorFourier.contDiff_fourierIntegral (-innerSL ℝ) (N := (k : ℕ∞))
    (f := f.frequency) (μ := volume) (fun n hn ↦ integrated_moment hs f n (by exact_mod_cast hn))

/-- The order-indexed derivative has a canonical frequency class. -/
def derivativeFrequency (α : MultiIndex d) (f : Hs s d E) (ξ : Domain d) : E :=
  multiSymbol α ξ • f.frequency ξ

theorem derivative_weight_le (α : MultiIndex d) (f : Hs s d E) (ξ : Domain d) :
    ‖weight ξ ^ (s - ((∑ j, α j : ℕ) : ℝ)) • derivativeFrequency α f ξ‖ ≤
      ‖f.stored ξ‖ := by
  let m := ∑ j, α j
  have hm : α ∈ indices d m := mem_indices.mpr le_rfl
  rw [← recover f, derivativeFrequency, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) _).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos ξ) _).le, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (norm_multiSymbol_le hm ξ)
    (Real.rpow_pos_of_pos (weight_pos ξ) _).le).trans_eq (weight_shift s m ξ)

theorem derivative_memLp (α : MultiIndex d) (f : Hs s d E) :
    MemLp (weighted (s - ((∑ j, α j : ℕ) : ℝ)) (derivativeFrequency α f)) 2 := by
  have hc : Continuous (multiSymbol α) := by
    rw [show multiSymbol α = symbol (coordinateDirections α) from
      funext fun ξ ↦ (symbol_coordinates α ξ).symm]
    exact continuous_symbol _
  have hm : AEStronglyMeasurable (derivativeFrequency α f) volume :=
    hc.aestronglyMeasurable.smul f.measurable_frequency
  exact (Lp.memLp f.stored).mono (weighted_measurable _ hm)
    (Eventually.of_forall (derivative_weight_le α f))

def partialClass (α : MultiIndex d) (f : Hs s d E) :
    Hs (s - ((∑ j, α j : ℕ) : ℝ)) d E :=
  ⟨(derivative_memLp α f).toLp _⟩

theorem frequency_partialClass (α : MultiIndex d) (f : Hs s d E) :
    (partialClass α f).frequency =ᵐ[volume] derivativeFrequency α f := by
  filter_upwards [(derivative_memLp α f).coeFn_toLp] with ξ hξ
  apply smul_right_injective E
    (Real.rpow_pos_of_pos (weight_pos ξ) (s - ((∑ j, α j : ℕ) : ℝ))).ne'
  dsimp only
  rw [recover]
  exact hξ

theorem norm_partialClass_le (α : MultiIndex d) (f : Hs s d E) :
    ‖partialClass α f‖ ≤ ‖f‖ := by
  change ‖(derivative_memLp α f).toLp _‖ ≤ ‖f.stored‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(derivative_memLp α f).coeFn_toLp] with ξ hξ
  rw [hξ]
  exact derivative_weight_le α f ξ

theorem directional_integral (hs : (k : ℝ) + d / 2 < s) (f : Hs s d E)
    (v : Fin n → Domain d) (hn : n ≤ k) (x : Domain d) :
    directional (List.ofFn v) f.representative x =
      ∫ ξ, kernel (2 * π) ξ x • symbol (List.ofFn v) ξ • f.frequency ξ := by
  let L : Domain d →L[ℝ] Domain d →L[ℝ] ℝ := -innerSL ℝ
  have hm (r : ℕ) (hr : (r : ℕ∞) ≤ k) := integrated_moment hs f r (by exact_mod_cast hr)
  have he := directional_eq_iteratedFDeriv isOpen_univ
    (representative_contDiff hs f).contDiffOn hn v (Set.mem_univ x)
  dsimp only at he
  rw [he]
  have hf := VectorFourier.iteratedFDeriv_fourierIntegral L hm f.measurable_frequency
    (n := n) (by exact_mod_cast hn)
  have hi := integrable_fourierPowSMulRight L (integrated_moment hs f n hn) f.measurable_frequency
  change iteratedFDeriv ℝ n (fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ f.frequency) x v = _
  rw [hf, Real.fourierIntegral_continuousMultilinearMap_apply' (L := L) hi]
  change 𝓕⁻ (fun ξ ↦ fourierPowSMulRight L f.frequency ξ n v) x = _
  rw [fourierInv_integral]
  simp_rw [L, inverse_symbol]

theorem derivative_threshold (hs : (k : ℝ) + d / 2 < s)
    {α : MultiIndex d} (ha : (∑ j, α j) ≤ k) :
    (d : ℝ) / 2 < s - ((∑ j, α j : ℕ) : ℝ) := by
  linarith [show ((∑ j, α j : ℕ) : ℝ) ≤ k by exact_mod_cast ha]

theorem partial_integral (hs : (k : ℝ) + d / 2 < s) (f : Hs s d E)
    {α : MultiIndex d} (ha : (∑ j, α j) ≤ k) (x : Domain d) :
    directional (coordinateDirections α) f.representative x =
      ∫ ξ, kernel (2 * π) ξ x • multiSymbol α ξ • f.frequency ξ := by
  let vs := coordinateDirections α
  have h := directional_integral hs f vs.get (by simpa only [vs, coordinateDirections_length]) x
  rw [List.ofFn_get] at h
  simpa only [vs, symbol_coordinates] using h

theorem partial_representative (hs : (k : ℝ) + d / 2 < s) (f : Hs s d E)
    {α : MultiIndex d} (ha : (∑ j, α j) ≤ k) :
    directional (coordinateDirections α) f.representative = (partialClass α f).representative := by
  funext x
  rw [partial_integral hs f ha, representative_integral]
  exact kernel_integral_congr (frequency_partialClass α f).symm _ _

theorem partial_decay (hs : (k : ℝ) + d / 2 < s) (f : Hs s d E)
    {α : MultiIndex d} (ha : (∑ j, α j) ≤ k) :
    Continuous (directional (coordinateDirections α) f.representative) ∧
      Tendsto (directional (coordinateDirections α) f.representative)
        (cocompact (Domain d)) (𝓝 0) := by
  rw [partial_representative hs f ha]
  exact ⟨representative_continuous (derivative_threshold hs ha) _,
    representative_decay (derivative_threshold hs ha) _⟩

theorem partial_bound [NeZero d] (hs : (k : ℝ) + d / 2 < s) (f : Hs s d E)
    {α : MultiIndex d} (ha : (∑ j, α j) ≤ k) (x : Domain d) :
    ‖directional (coordinateDirections α) f.representative x‖ ≤
      (embeddingConstant d (s - ((∑ j, α j : ℕ) : ℝ))).toReal * ‖f‖ ∧
    (embeddingConstant d (s - ((∑ j, α j : ℕ) : ℝ))).toReal * ‖f‖ ≤
      (embeddingConstant d (s - k)).toReal * ‖f‖ := by
  rw [partial_representative hs f ha]
  refine ⟨(representative_bound (derivative_threshold hs ha) _ _).trans
    (mul_le_mul_of_nonneg_left (norm_partialClass_le α f) ENNReal.toReal_nonneg), ?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have ht := ((embeddingConstant_lt_top_iff d (s - k)).mpr (by linarith)).ne
  exact ENNReal.toReal_mono ht (embeddingConstant_antitone d
    (sub_le_sub_left (by exact_mod_cast ha) s))

end Hs
end Curvature.Sobolev
