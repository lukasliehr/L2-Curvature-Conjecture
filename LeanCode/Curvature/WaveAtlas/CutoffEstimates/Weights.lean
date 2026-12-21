import Curvature.WaveAtlas.CutoffEstimates.Size
import Curvature.WaveAtlas.CutoffEstimates.Extension

/-!
# Weighted fill and the unweighted Leibniz terms

For `st:fd203-3:cut` keep the cutoff coefficient separate from
the bound on the input. If an undifferentiated metric component
occurs in a positive-order Leibniz term, the cutoff carries a
positive-order derivative. Its coefficient absorbs one factor
of the exterior weight.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.WaveAtlas.CutoffEstimates

open Weighted
open Sobolev (axis)
open Mixed (derivs subindices mem_subindices binomial)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {χ : X → ℝ} {V : Region} {f k : X → E}
    {α β : Weighted.Index} {s j : ℕ}


def weightedCost (χ : X → ℝ) (j : ℕ) := 1 + ENNReal.ofReal (4*√10) * size χ j

theorem weighted_one (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ V)
    (hf : ContDiffOn ℝ ∞ f V) (hs' : s ≤ 2) (δ : ℝ) :
    weightedNorm ⊤ s δ (χ • f) ≤ weightedCost χ 2 * weightedNorm V s δ f := by
  rw [restrict_weighted hχ hs hf]
  by_cases hh : weightedNorm V s δ f < ⊤
  · have hm : MemWeighted V s δ f := ⟨local_all hf s,hh⟩
    refine (Multiplier.bound hm hχ.contDiffOn hs').trans (mul_le_mul_left ?_ _)
    exact (mul_le_mul_right (size_le χ V (j := 2) (by omega : s ≤ 2+1)) _).trans le_add_self
  · have hc : weightedCost χ 2 ≠ 0 :=
      ne_of_gt (zero_lt_one.trans_le (le_self_add : 1 ≤ weightedCost χ 2))
    rw [le_top.antisymm (not_lt.mp hh),ENNReal.mul_top hc]
    exact le_top

def plain (V : Region) (χ : X → ℝ) (f : X → E) (α β : Weighted.Index) (x : X) :=
  derivs axis (α-β) χ x • derivative V β f x

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem coefficient_bound (χ : X → ℝ) {a : Weighted.Index} (ha : degree a ≤ j+1)
    {z g : X → E} (hg : AEStronglyMeasurable g (vol V))
    (h : ∀ x, ‖z x‖ ≤ ‖Multiplier.coefficient χ a x‖ * ‖g x‖) :
    eLpNorm z 2 (vol V) ≤ size χ j * eLpNorm g 2 (vol V) := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hg
  filter_upwards [Multiplier.ae_bound (Ω := V) χ ha] with x hx
  have hh : ‖z x‖ₑ ≤ ‖Multiplier.coefficient χ a x‖ₑ * ‖g x‖ₑ := by
    simpa only [← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)] using
      ENNReal.ofReal_le_ofReal (h x)
  exact hh.trans (mul_le_mul_left (hx.trans (size_le χ V le_rfl)) _)

theorem ordinary (hf : ContDiffOn ℝ ∞ f V) (χ : X → ℝ) (ha : degree α ≤ j+1)
    (hb : β ∈ subindices α) :
    eLpNorm (plain V χ f α β) 2 (vol V) ≤ size χ j * eLpNorm (derivative V β f) 2 (vol V) := by
  have hd := (degree_mono (mem_subindices.mp hb)).trans ha
  have hs : degree (α-β) ≤ j+1 :=
    (degree_mono (show α-β ≤ α from fun i => Nat.sub_le _ _)).trans ha
  refine coefficient_bound χ hs ((local_all hf _).partial_local hd).aestronglyMeasurable
    (fun x => ?_)
  rw [plain,norm_smul,Multiplier.coefficient,norm_mul,Real.norm_of_nonneg
    (pow_nonneg (weight_pos x).le _)]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (weight_ge_one x))) (norm_nonneg _)

theorem undifferentiated (hf : ContDiffOn ℝ ∞ f V) (χ : X → ℝ)
    (hpos : 0 < degree α) (ha : degree α ≤ j+1) :
    eLpNorm (plain V χ f α 0) 2 (vol V) ≤ size χ j * weightedNorm V 2 (-1/2) f := by
  have hz : degree 0 ≤ 2 := by simp
  refine le_trans ?_ (mul_le_mul_right (partial_le_weightedNorm f (-1/2) V hz) _)
  refine coefficient_bound χ ha
    ((local_all hf 2).weighted_measurable (δ := -1/2) ⟨0,mem_indices.mpr hz⟩) (fun x => ?_)
  have hw : weight x ≤ weight x ^ degree α :=
    (pow_one _).symm.trans_le (pow_le_pow_right₀ (weight_ge_one x) hpos)
  have he : factor (-1/2) 0 x = (weight x)⁻¹ := by
    rw [factor,show exponent (-1/2) 0 = -1 by norm_num [exponent],Real.rpow_neg_one]
  rw [plain,show α-0 = α by funext i; exact Nat.sub_zero _,norm_smul,Multiplier.coefficient,norm_mul,weightedPartial,norm_smul,
    Real.norm_of_nonneg (factor_pos _ _ _).le,he,
    Real.norm_of_nonneg (pow_nonneg (weight_pos x).le _)]
  calc
    _ = (weight x * ‖derivs axis α χ x‖) * ((weight x)⁻¹ * ‖derivative V 0 f x‖) := by
      have := weight_pos x
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) (mul_nonneg (inv_nonneg.mpr (weight_pos x).le)
        (norm_nonneg _))

end Curvature.WaveAtlas.CutoffEstimates
