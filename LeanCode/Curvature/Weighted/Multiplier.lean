import Curvature.Weighted.Products.Basic
import Curvature.Weighted.Conventions
import Curvature.Wave.Multipliers.Constants

/-!
# Weighted chart multipliers through order two

Lemma 16.15 (`st:fd016-1:weighted-multiplier`). The output uses
the original multi-index norm on the entire open set. In particular
the mixed contributions along the same axis occur with multiplicity
two. Only the local product rule is needed without derivative bounds.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Real
noncomputable section

namespace Curvature.Weighted
open Sobolev (axis)
open Mixed (subindices mem_subindices binomial derivs smooth_derivs)

namespace Multiplier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {s : ℕ} {δ : ℝ} {m : X → ℝ} {f : X → E} {α β : Index}

def coefficient (m : X → ℝ) (α : Index) (x : X) :=
  weight x ^ degree α * derivs axis α m x

def size (Ω : Region) (s : ℕ) (m : X → ℝ) :=
  ⨆ α : JetIndex s, eLpNorm (coefficient m α.val) ⊤ (vol Ω)

theorem ae_bound (m : X → ℝ) (hα : degree α ≤ s) :
    ∀ᵐ x ∂vol Ω, ‖coefficient m α x‖ₑ ≤ size Ω s m := by
  filter_upwards [enorm_ae_le_eLpNormEssSup (coefficient m α) (vol Ω)] with x hx
  exact hx.trans (le_iSup (fun a : JetIndex s => eLpNorm (coefficient m a.val) ⊤ (vol Ω))
    ⟨α,mem_indices.mpr hα⟩)

theorem exponent_split (δ : ℝ) (h : β ≤ α) (x : X) :
    factor δ α x = weight x ^ degree (α-β) * factor δ β x := by
  have he : degree (α-β) + degree β = degree α := by
    rw [degree,degree,degree,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (h i)
  rw [factor,factor,← Real.rpow_natCast,← Real.rpow_add (weight_pos _)]
  congr 1
  unfold exponent
  rw [← he,Nat.cast_add]
  ring

def term (Ω : Region) (δ : ℝ) (m : X → ℝ) (f : X → E) (α β : Index) (x : X) :=
  (binomial α β : ℝ) • (coefficient m (α-β) x • weightedPartial Ω δ β f x)

theorem expansion (δ : ℝ) (m : X → ℝ) (f : X → E) (α : Index) :
    (fun x => factor δ α x • productPartial Ω m f α x) =
      ∑ β ∈ subindices α, term Ω δ m f α β := by
  funext x
  rw [productPartial,Finset.smul_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [term,weightedPartial,coefficient,← Nat.cast_smul_eq_nsmul ℝ,
    exponent_split δ (mem_subindices.mp hβ)]
  simp only [smul_smul]
  congr 1
  ring

variable [CompleteSpace E] (hf : MemWeighted Ω s δ f)
    (hm : ContDiffOn ℝ ∞ m Ω) (hα : degree α ≤ s)

include hf hm hα in
theorem term_measurable (β : Index) (hβ : β ∈ subindices α) :
    AEStronglyMeasurable (term Ω δ m f α β) (vol Ω) := by
  have h := (degree_mono (mem_subindices.mp hβ)).trans hα
  have hc : ContinuousOn (coefficient m (α-β)) Ω :=
    (weight_smooth.continuous.pow _).continuousOn.mul
      (smooth_derivs axis hm Ω.isOpen _).continuousOn
  exact (hc.aestronglyMeasurable Ω.isOpen.measurableSet |>.smul
    (hf.1.weighted_measurable (δ := δ) ⟨β,mem_indices.mpr h⟩)).const_smul _

include hf hα in
theorem term_bound (m : X → ℝ) (β : Index) (hβ : β ∈ subindices α) :
    eLpNorm (term Ω δ m f α β) 2 (vol Ω) ≤
      ENNReal.ofReal (binomial α β) * (size Ω s m * weightedNorm Ω s δ f) := by
  have hh := (degree_mono (mem_subindices.mp hβ)).trans hα
  have hg := hf.1.weighted_measurable (δ := δ) ⟨β,mem_indices.mpr hh⟩
  have hc : degree (α-β) ≤ s := (degree_mono (show α-β ≤ α from fun i => Nat.sub_le (α i) (β i))).trans hα
  change eLpNorm ((binomial α β : ℝ) • (fun x =>
    coefficient m (α-β) x • weightedPartial Ω δ β f x)) 2 (vol Ω) ≤ _
  rw [eLpNorm_const_smul,Real.enorm_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_right (le_trans ?_ (mul_le_mul_right (hf.partial_le hh) _)) _
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hg
  filter_upwards [ae_bound (Ω := Ω) m hc] with x hx
  rw [enorm_smul]
  exact mul_le_mul_left hx _

include hf hm hα in
theorem derivative_bound (hs : s ≤ 2) :
    eLpNorm (weightedPartial Ω δ α (fun x => m x • f x)) 2 (vol Ω) ≤
      4 * (size Ω s m * weightedNorm Ω s δ f) := by
  have he := (hf.1.product_formula hm hα).fun_comp id
  have hh : weightedPartial Ω δ α (fun x => m x • f x) =ᵐ[vol Ω]
      (fun x => factor δ α x • productPartial Ω m f α x) :=
    he.mono fun x hx => congrArg (factor δ α x • ·) hx
  rw [eLpNorm_congr_ae hh,expansion]
  refine (eLpNorm_sum_le (term_measurable hf hm hα) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    ((Finset.sum_le_sum (term_bound hf hα m)).trans ?_)
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _),
    Wave.Multipliers.total_binomial]
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_ofNat (n := 4)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (hα.trans hs)).trans_eq (by norm_num))

theorem count_bound (hs : s ≤ 2) : jetCount s ≤ ENNReal.ofReal (√10) := by
  rw [jetCount,jetIndex_card,Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),ENNReal.ofReal_ofNat]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  have hc : (s+3).choose 3 ≤ 10 := by interval_cases s <;> decide
  exact_mod_cast hc

include hf hm in
theorem bound (hs : s ≤ 2) :
    weightedNorm Ω s δ (fun x => m x • f x) ≤
      ENNReal.ofReal (4*√10) * size Ω s m * weightedNorm Ω s δ f := by
  refine (weightedNorm_le_of_partials
    (fun a => derivative_bound hf hm (mem_indices.mp a.property) hs)).trans ?_
  refine (mul_le_mul_left (count_bound hs) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  ring

include hf hm in
theorem weighted_multiplier (hs : s ≤ 2) (ht : size Ω s m < ⊤) :
    MemWeighted Ω s δ (fun x => m x • f x) ∧
    weightedNorm Ω s δ (fun x => m x • f x) ≤
      ENNReal.ofReal (4*√10) * size Ω s m * weightedNorm Ω s δ f :=
  ⟨⟨hf.1.mul_smooth hm,(bound hf hm hs).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht) hf.2)⟩,bound hf hm hs⟩

end Multiplier
end Curvature.Weighted
