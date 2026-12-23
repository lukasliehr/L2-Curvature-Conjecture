import Curvature.Extension.DatumNorms.Local
import Curvature.Elliptic.ReferenceChart.Spaces
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Weighted sizes of the original cap

Lemma `st:q2-unit:datum-norms`. The buffer, extension and reference sizes of a smooth matrix field
are the sum with the base `1 + |X|`, its square sum, and the square sum with the smooth weight. The
exponents which occur are at least minus one, so replacing the base costs the factor `√2`. The other
two comparisons are Cauchy's inequality over the finite list of multi-indices.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace Curvature.Extension.DatumNorms

open Weighted
open Extension.Classical (multiNorm sumNorm termNorm)

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- The weight `v = 1 + |X|`. -/
def base (x : X) : ℝ := 1 + ‖x‖

/-- The weight `w = (1 + |X|²)^(1/2)`. -/
def smoothBase (x : X) : ℝ := √(1 + ‖x‖ ^ 2)

theorem base_pos (x : X) : 0 < base x := by unfold base; positivity

theorem smoothBase_pos (x : X) : 0 < smoothBase x := by unfold smoothBase; positivity

theorem base_comparison (x : X) : smoothBase x ≤ base x ∧ base x ≤ √2 * smoothBase x :=
  Extension.Classical.weight_comparison x

/-- `∂_X^α F`, the classical partial derivative, with each multi-index counted once. -/
def partialOf (α : Index) (F : X → Mat₃) : X → Mat₃ := Mixed.derivs Sobolev.axis α F

/-- `A_α(z) = ‖z^(|α|-δ-3/2) ∂^α F‖₂`. -/
def part (z : X → ℝ) (δ : ℝ) (F : X → Mat₃) (α : Index) : ℝ≥0∞ :=
  eLpNorm (fun x => z x ^ ((degree α : ℝ) - δ - 3 / 2) • partialOf α F x) 2 volume

/-- `H_b`, the sum of the individual sizes. -/
def bufferSize (F : X → Mat₃) (r : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ∑ α : JetIndex r, part base δ F α.val

/-- `H_e`, the square sum with the base `1 + |X|`. -/
def extensionSize (F : X → Mat₃) (r : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  (∑ α : JetIndex r, part base δ F α.val ^ 2) ^ (1 / 2 : ℝ)

/-- `H_s`, the square sum with the smooth weight. -/
def referenceSize (F : X → Mat₃) (r : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  (∑ α : JetIndex r, part smoothBase δ F α.val ^ 2) ^ (1 / 2 : ℝ)

/-- `M_{j,i} = H_i(g - e; j+2, -1/2) + H_i(k; j+1, -3/2)`. -/
def datumSize (H : (X → Mat₃) → ℕ → ℝ → ℝ≥0∞) (g k : X → Mat₃) (j : ℕ) : ℝ≥0∞ :=
  H (fun x => g x - euclidean) (j + 2) (-1 / 2) + H k (j + 1) (-3 / 2)

/-- `N_j`, the number of multi-indices through degree `j + 2`. -/
def indexCount (j : ℕ) : ℕ := Fintype.card (JetIndex (j + 2))

theorem indexCount_eq (j : ℕ) : indexCount j = (j + 5).choose 3 := jetIndex_card (j + 2)

theorem indexCount_zero : indexCount 0 = 10 := by
  rw [indexCount_eq]
  rfl

theorem indexCount_mono (j : ℕ) : Fintype.card (JetIndex (j + 1)) ≤ indexCount j := by
  rw [indexCount_eq, jetIndex_card]
  exact Nat.choose_le_choose 3 (by omega)

/-- Each size is the square root of the integral of the squared length of the nine entries. -/
theorem part_sq {z : X → ℝ} (hz : ∀ x, 0 < z x) (δ : ℝ) (F : X → Mat₃) (α : Index) :
    part z δ F α ^ 2 = ∫⁻ x, ENNReal.ofReal (z x ^ (-2 * δ - 3 + 2 * (degree α : ℝ)) *
      ∑ i, ∑ j, partialOf α F x i j ^ 2) := by
  have he := eLpNorm_two_sq ⊤ (fun x => z x ^ exponent δ α • partialOf α F x)
  rw [vol_top] at he
  refine he.trans ?_
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  exact lintegral_congr fun x => by rw [power_length (hz x), frobenius_norm_sq]

/-! ### Agreement with the norms of the three constructions -/

variable {F : X → Mat₃}

theorem derivative_smooth (hF : ContDiff ℝ ∞ F) (α : Index) :
    derivative ⊤ α F =ᵐ[volume] partialOf α F := by
  have h := derivative_classical (Ω := ⊤) (s := degree α) (f := F)
    (hF.of_le (mod_cast le_top)).contDiffOn le_rfl
  rwa [vol_top] at h

theorem part_base (hF : ContDiff ℝ ∞ F) (δ : ℝ) (α : Index) :
    part base δ F α = termNorm ⊤ δ α F := by
  rw [termNorm, vol_top]
  refine eLpNorm_congr_ae ?_
  filter_upwards [derivative_smooth hF α] with x hx
  rw [Extension.Classical.term, hx]
  rfl

theorem part_smoothBase (hF : ContDiff ℝ ∞ F) (δ : ℝ) (α : Index) :
    part smoothBase δ F α = eLpNorm (weightedPartial ⊤ δ α F) 2 (vol ⊤) := by
  rw [vol_top]
  refine eLpNorm_congr_ae ?_
  filter_upwards [derivative_smooth hF α] with x hx
  rw [weightedPartial, hx]
  rfl

/-- `H_b`, `H_e`, `H_s` are the sizes of Definitions `st:fd038-2:conventions`,
`st:nonlinear:weighted` and `st:weighted:spaces`. -/
theorem sizes_eq (hF : ContDiff ℝ ∞ F) (r : ℕ) (δ : ℝ) :
    bufferSize F r δ = Elliptic.ReferenceChart.weighted r δ F ∧
      extensionSize F r δ = multiNorm ⊤ r δ F ∧
      referenceSize F r δ = weightedNorm ⊤ r δ F := by
  refine ⟨Finset.sum_congr rfl fun α _ => part_base hF δ α.val, ?_, ?_⟩
  · exact congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl fun α _ => by rw [part_base hF])
  · exact congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl fun α _ => by rw [part_smoothBase hF])

/-- The derivatives are weak derivatives and locally square integrable. -/
theorem smooth_local (hF : ContDiff ℝ ∞ F) (r : ℕ) :
    LocalSobolev ⊤ r F ∧ Elliptic.ReferenceChart.Partials r F := by
  have h : LocalSobolev ⊤ r F := classical_localSobolev (hF.of_le (mod_cast le_top)).contDiffOn
  exact ⟨h, fun α => ⟨_, h.weak α⟩⟩

/-! ### The comparisons -/

/-- Exponents at least minus one cost at most `√2`. -/
theorem power_comparison (x : X) {p : ℝ} (hp : -1 ≤ p) :
    smoothBase x ^ p ≤ √2 * base x ^ p := by
  obtain ⟨hl, hu⟩ := base_comparison x
  have hw := smoothBase_pos x
  have hv := base_pos x
  have h₂ : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  rcases le_or_gt 0 p with h | h
  · exact (Real.rpow_le_rpow hw.le hl h).trans
      (le_mul_of_one_le_left (Real.rpow_pos_of_pos hv p).le h₂)
  · have hq : 0 ≤ -p := by linarith
    have hi : base x ^ (-p) ≤ √2 * smoothBase x ^ (-p) := by
      refine (Real.rpow_le_rpow hv.le hu hq).trans ?_
      rw [Real.mul_rpow (Real.sqrt_nonneg _) hw.le]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le h₂ (by linarith)).trans_eq (Real.rpow_one _))
        (Real.rpow_pos_of_pos hw _).le
    rw [Real.rpow_neg hv.le, Real.rpow_neg hw.le] at hi
    have h₃ := Real.rpow_pos_of_pos hw p
    have h₄ := Real.rpow_pos_of_pos hv p
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h₄ h₃] at hi
    linarith

theorem part_comparison (F : X → Mat₃) {δ : ℝ} (hδ : δ ≤ -1 / 2) (α : Index) :
    part smoothBase δ F α ≤ ENNReal.ofReal √2 * part base δ F α := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) 2
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (smoothBase_pos x) _).le,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (base_pos x) _).le, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (power_comparison x ?_) (norm_nonneg _)
  have : (0 : ℝ) ≤ degree α := Nat.cast_nonneg _
  linarith

theorem reference_le (F : X → Mat₃) (r : ℕ) {δ : ℝ} (hδ : δ ≤ -1 / 2) :
    referenceSize F r δ ≤ ENNReal.ofReal √2 * extensionSize F r δ := by
  have hs : ∑ α : JetIndex r, part smoothBase δ F α.val ^ 2 ≤
      ENNReal.ofReal √2 ^ 2 * ∑ α : JetIndex r, part base δ F α.val ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => by
      rw [← mul_pow]
      exact pow_le_pow_left' (part_comparison F hδ α.val) 2
  refine (ENNReal.rpow_le_rpow hs (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, one_div,
    ENNReal.rpow_rpow_inv two_ne_zero, extensionSize, one_div]

theorem extension_buffer (hF : ContDiff ℝ ∞ F) (r : ℕ) (δ : ℝ) :
    extensionSize F r δ ≤ bufferSize F r δ ∧
      bufferSize F r δ ≤
        ENNReal.ofReal √(Fintype.card (JetIndex r)) * extensionSize F r δ := by
  obtain ⟨hb, he, _⟩ := sizes_eq hF r δ
  rw [hb, he]
  exact Extension.Classical.sum_comparison ⊤ r δ F

/-- **Lemma `st:q2-unit:datum-norms`.** The reference, extension and buffer sizes of a smooth pair
are equivalent, with the explicit constants `√2` and `√N_j`, where `N_0 = 10`. -/
theorem datum_norms {g k : X → Mat₃} (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (j : ℕ) :
    datumSize referenceSize g k j ≤ ENNReal.ofReal √2 * datumSize extensionSize g k j ∧
      datumSize extensionSize g k j ≤ datumSize bufferSize g k j ∧
      datumSize bufferSize g k j ≤
        ENNReal.ofReal √(indexCount j) * datumSize extensionSize g k j ∧
      indexCount 0 = 10 := by
  have hh : ContDiff ℝ ∞ (fun x => g x - euclidean) := hg.sub contDiff_const
  have hN : ENNReal.ofReal √(Fintype.card (JetIndex (j + 1))) ≤
      ENNReal.ofReal √(indexCount j) :=
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by exact_mod_cast indexCount_mono j))
  refine ⟨?_, ?_, ?_, indexCount_zero⟩
  · rw [datumSize, datumSize, mul_add]
    exact add_le_add (reference_le _ _ le_rfl) (reference_le _ _ (by norm_num))
  · exact add_le_add (extension_buffer hh _ _).1 (extension_buffer hk _ _).1
  · rw [datumSize, datumSize, mul_add]
    exact add_le_add (extension_buffer hh _ _).2
      ((extension_buffer hk _ _).2.trans (mul_le_mul_left hN _))

end Curvature.Extension.DatumNorms
