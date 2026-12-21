import Curvature.WaveAtlas.CutoffEstimates.Weights

/-!
# Unweighted derivative bounds for the fills

For `st:fd203-3:cut` apply the full local Leibniz rule before
combining the coordinate arrays. The sum of the coefficients is
two to the order, regardless of repeated directions.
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


def partialCost (χ : X → ℝ) (j : ℕ) := ENNReal.ofReal ((2:ℝ)^(j+1)) * size χ j

def term (V : Region) (χ : X → ℝ) (f : X → E) (α β : Weighted.Index) :=
  (binomial α β : ℝ) • plain V χ f α β

omit [CompleteSpace E] in
theorem expansion (V : Region) (χ : X → ℝ) (f : X → E) (α : Weighted.Index) :
    productPartial V χ f α = ∑ β ∈ subindices α, term V χ f α β := by
  funext x
  rw [productPartial,Finset.sum_apply]
  exact Finset.sum_congr rfl fun β _ =>
    (Nat.cast_smul_eq_nsmul ℝ (binomial α β) (plain V χ f α β x)).symm

theorem term_measurable (hχ : ContDiff ℝ ∞ χ) (hf : ContDiffOn ℝ ∞ f V)
    (α β : Weighted.Index) :
    AEStronglyMeasurable (term V χ f α β) (vol V) := by
  have hd := ((local_all hf (degree β)).partial_local (α := β) le_rfl).aestronglyMeasurable
  have hc : Continuous (derivs axis (α-β) χ) :=
    continuousOn_univ.mp (Mixed.smooth_derivs axis hχ.contDiffOn isOpen_univ _).continuousOn
  exact (hc.aestronglyMeasurable.smul hd).const_smul _

theorem partial_bound (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ V)
    (hf : ContDiffOn ℝ ∞ f V) (ha : degree α ≤ j+1) {K : ℝ≥0∞}
    (h : ∀ β ∈ subindices α, eLpNorm (plain V χ f α β) 2 (vol V) ≤ size χ j * K) :
    eLpNorm (derivative ⊤ α (χ • f)) 2 (vol ⊤) ≤ partialCost χ j * K := by
  have hp := (local_all hf _).product_formula hχ.contDiffOn ha
  have hm (β) (hb : β ∈ subindices α) :
      eLpNorm (term V χ f α β) 2 (vol V) ≤
        ENNReal.ofReal (binomial α β) * (size χ j * K) := by
    rw [term,eLpNorm_const_smul,Real.enorm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_right (h β hb) _
  change derivative V α (χ • f) =ᵐ[vol V] productPartial V χ f α at hp
  rw [restrict_norm hχ hs hf,eLpNorm_congr_ae hp,expansion]
  refine (eLpNorm_sum_le (fun β _ => term_measurable hχ hf α β) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    ((Finset.sum_le_sum hm).trans ?_)
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _),
    Wave.Multipliers.total_binomial,partialCost,mul_assoc]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha)) _

theorem unweighted_one (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ V)
    (hk : ContDiffOn ℝ ∞ k V) (j : ℕ) :
    unweightedNorm ⊤ j (χ • k) ≤ jetCount j * partialCost χ j * unweightedNorm V j k := by
  rw [mul_assoc]
  apply unweightedNorm_le_of_partials
  intro a
  have ha := mem_indices.mp a.property
  refine partial_bound hχ hs hk (ha.trans (Nat.le_succ j)) (fun β hb => ?_)
  have hd := (degree_mono (mem_subindices.mp hb)).trans ha
  have hu : eLpNorm (derivative V β k) 2 (vol V) ≤ unweightedNorm V j k := by
    apply le_of_sq_eNorm
    rw [unweightedNorm_sq,unweightedSq]
    have hh := Finset.single_le_sum (f := fun b : JetIndex j =>
      eLpNorm (derivative V b.val k) 2 (vol V)^2) (fun _ _ => zero_le)
      (Finset.mem_univ (⟨β,mem_indices.mpr hd⟩ : JetIndex j))
    exact hh
  exact (ordinary hk χ (ha.trans (Nat.le_succ j)) hb).trans (mul_le_mul_right hu _)

end Curvature.WaveAtlas.CutoffEstimates
