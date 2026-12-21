import Curvature.WaveAtlas.CutoffEstimates.Leibniz
import Curvature.WaveAtlas.Spatial

/-!
# Weighted and unweighted cutoff estimates for the wave atlas

Analytic step of `st:fd203-3:cut`. One constant depending only on
the fixed cutoff and the order controls both filled arrays. The
order-zero metric term carries the inverse exterior weight. All
positive metric derivatives are paid for by the unweighted norm
of the first gradient through the indicated order.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.WaveAtlas.CutoffEstimates

open Weighted
open Sobolev (axis classicalGradient)
open Mixed (derivs subindices mem_subindices binomial)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {χ : X → ℝ} {V : Region} {f k : X → E}
    {α β : Weighted.Index} {s j : ℕ}


def cost (χ : X → ℝ) (j : ℕ) :=
  max (weightedCost χ j)
    (max (Spatial.gradientFactor j * partialCost χ j) (jetCount j * partialCost χ j))

theorem cost_finite (hχ : ContDiff ℝ ∞ χ) (hb : ∀ x, χ x ∈ Icc (0:ℝ) 1) {R : ℝ}
    (hc : ∃ c : ℝ, ∀ x : X, R+3 < ‖x‖ → χ x = c) (j : ℕ) : cost χ j < ⊤ := by
  have hh := size_finite hχ hb hc j
  have hp : partialCost χ j < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh
  exact max_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh⟩)
    (max_lt (ENNReal.mul_lt_top (Spatial.gradientFactor_finite _) hp)
      (ENNReal.mul_lt_top (jetCount_lt_top _) hp))

theorem weighted (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ V)
    (hf : ContDiffOn ℝ ∞ f V) (hk : ContDiffOn ℝ ∞ k V) :
    weightedNorm ⊤ 2 (-1/2) (χ • f) + weightedNorm ⊤ 1 (-3/2) (χ • k) ≤
      cost χ 2 * (weightedNorm V 2 (-1/2) f + weightedNorm V 1 (-3/2) k) := by
  rw [mul_add]
  exact add_le_add
    ((weighted_one hχ hs hf le_rfl _).trans (mul_le_mul_left (le_max_left _ _) _))
    ((weighted_one hχ hs hk (by decide : 1 ≤ 2) _).trans (mul_le_mul_left (le_max_left _ _) _))

variable [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
theorem gradient (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ V)
    (hf : ContDiffOn ℝ ∞ f V) (j : ℕ) :
    unweightedNorm ⊤ j (classicalGradient (χ • f)) ≤
      Spatial.gradientFactor j * partialCost χ j *
        (weightedNorm V 2 (-1/2) f + unweightedNorm V j (classicalGradient f)) := by
  letI := FiniteDimensional.complete ℝ E
  rw [mul_assoc]
  refine Spatial.gradient_le_of_partials
    (show ContDiffOn ℝ ∞ (χ • f) (⊤ : Region) from (smooth hχ hs hf).contDiffOn)
    (fun a ha => ?_)
  have ha' := mem_indices.mp a.property
  refine partial_bound hχ hs hf ha' (fun β hb => ?_)
  by_cases h : β = 0
  · subst β
    exact (undifferentiated hf χ ha ha').trans (mul_le_mul_right le_self_add _)
  have he := (degree_mono (mem_subindices.mp hb)).trans ha'
  have ht := Spatial.partial_le_gradient hf (Nat.pos_of_ne_zero (mt degree_eq_zero.mp h)) he
  exact (ordinary hf χ ha' hb).trans (mul_le_mul_right (ht.trans le_add_self) _)

omit [CompleteSpace E] in
theorem unweighted (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ V)
    (hf : ContDiffOn ℝ ∞ f V) (hk : ContDiffOn ℝ ∞ k V) (j : ℕ) :
    unweightedNorm ⊤ j (classicalGradient (χ • f)) + unweightedNorm ⊤ j (χ • k) ≤
      cost χ j * (weightedNorm V 2 (-1/2) f + unweightedNorm V j (classicalGradient f) +
        unweightedNorm V j k) := by
  letI := FiniteDimensional.complete ℝ E
  rw [mul_add]
  exact add_le_add
    ((gradient hχ hs hf j).trans (mul_le_mul_left ((le_max_left _ _).trans (le_max_right _ _)) _))
    ((unweighted_one hχ hs hk j).trans
      (mul_le_mul_left ((le_max_right _ _).trans (le_max_right _ _)) _))

end Curvature.WaveAtlas.CutoffEstimates
