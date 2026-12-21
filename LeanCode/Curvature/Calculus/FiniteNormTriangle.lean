import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Triangle inequalities for finite integral norms

Part 18, `st:xb-181:finite-norm-triangle`. The real norm is mathlib's
`lpNorm`. We identify it with both integral formulas at every positive
integer exponent, in particular two and six.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace Curvature.FiniteNorm

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {p : ℕ} {f g : X → V}

/-- The extended power integral, before taking its root. -/
def power (μ : Measure X) (p : ℕ) (u : X → V) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ p) ∂μ

theorem extended (μ : Measure X) (hp : 0 < p) (u : X → V) :
    eLpNorm u p μ = power μ p u ^ (1 / (p : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) (by simp)]
  simp only [power, ENNReal.toReal_natCast, ENNReal.rpow_natCast,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem mem_iff (hp : 0 < p) :
    MemLp f p μ ↔ AEStronglyMeasurable f μ ∧ power μ p f < ⊤ := by
  rw [MemLp, extended μ hp, ENNReal.rpow_lt_top_iff_of_pos (by positivity)]

theorem formulas (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    lpNorm f p μ = (power μ p f).toReal ^ (1 / (p : ℝ)) ∧
    (∫ x, ‖f x‖ ^ p ∂μ) = (power μ p f).toReal := by
  constructor
  · rw [← toReal_eLpNorm hf, extended μ hp, ENNReal.toReal_rpow]
  · exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity)
      ((continuous_norm.pow p).comp_aestronglyMeasurable hf)

theorem add (hp : 0 < p) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfp : power μ p f < ⊤) (hgp : power μ p g < ⊤) :
    (AEStronglyMeasurable (f + g) μ ∧ power μ p (f + g) < ⊤) ∧
      lpNorm (f + g) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  have H := (mem_iff hp).mpr ⟨hf, hfp⟩
  exact ⟨(mem_iff hp).mp (H.add ((mem_iff hp).mpr ⟨hg, hgp⟩)),
    lpNorm_add_le H (by exact_mod_cast Nat.succ_le_of_lt hp)⟩

/-- The empty family is allowed as well. -/
theorem sum {ι : Type*} {s : Finset ι} {u : ι → X → V} (hp : 0 < p)
    (hu : ∀ i ∈ s, AEStronglyMeasurable (u i) μ ∧ power μ p (u i) < ⊤) :
    (AEStronglyMeasurable (∑ i ∈ s, u i) μ ∧ power μ p (∑ i ∈ s, u i) < ⊤) ∧
      lpNorm (∑ i ∈ s, u i) p μ ≤ ∑ i ∈ s, lpNorm (u i) p μ := by
  have H (i) (hi : i ∈ s) := (mem_iff hp).mpr (hu i hi)
  exact ⟨(mem_iff hp).mp (memLp_finsetSum' s H),
    lpNorm_sum_le H (by exact_mod_cast Nat.succ_le_of_lt hp)⟩

end Curvature.FiniteNorm
