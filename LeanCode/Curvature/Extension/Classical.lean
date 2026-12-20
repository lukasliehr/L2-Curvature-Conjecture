import Curvature.Extension.Classical.Boundary
import Curvature.Extension.Classical.Final.Conclusions
import Curvature.Extension.Classical.Final.Annulus

/-!
# A single smooth, tame, quantitatively controlled extension

Theorem 42.12 (`repair:classical-extension:theorem`). The smallness
threshold is fixed before the input data and is independent of every
higher order. Both sign choices, the reapplication to the resulting
fields and all annular and weighted estimates use the same selection.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open scoped ENNReal ContDiff

noncomputable section

namespace Curvature.Extension.Classical

open Boundary Low Residual Final
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

variable {c : Choices} {s : Param → Correction} {K : ℝ} {M : ℕ → ℝ}

/-- The two positive families are chosen outside the quantifier over data.
The smooth fields are unique for this selection, including on the sphere. -/
def ExtensionBounds (c : Choices) (s : Param → Correction) (δ₀ C : ℝ) : Prop :=
  ∃ (σ : ℝ) (Ctame Cann : ℕ → ℝ),
    0 < σ ∧ σ ≤ 1 ∧
    (∀ j, 2 ≤ j → 0 < Ctame j) ∧ (∀ m, 0 < Cann m) ∧
    dataThreshold δ₀ C σ ∈ Ioc (0 : ℝ) 1 ∧ 0 < extensionConstant C ∧
    ∀ d : Data, d.δ < ENNReal.ofReal (dataThreshold δ₀ C σ) →
      ∃! w : Fields c d s, Conclusion w (extensionConstant C) Ctame Cann

/-- Assembly for every admissible choice of the constants and branch. -/
theorem extension (h : Estimates c K M) (b : Branch c K M s) {ε CP : ℝ}
    {L : ℕ → ℝ → ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (hp : 0 < CP)
    (hfree : ∀ d : Data, Weighted.unweightedNorm (B 1) 2 d.perturbation ≤ ENNReal.ofReal ε →
      FreeBounds c d CP L) :
    ExtensionBounds c s (smallness ε CP (threshold τ K M)) (lowConstant K CP M) := by
  let δ₀ := smallness ε CP (threshold τ K M)
  let C := lowConstant K CP M
  have hc : 1 ≤ C := le_max_left _ _
  have h₀ : 0 < δ₀ := smallness_pos he hp h.sizes.threshold_pos
  have h₁ : δ₀ ≤ 1 := (min_le_left _ _).trans he₁
  obtain ⟨B,hB,hpath⟩ := smooth h b he he₁ hp hfree
  obtain ⟨σ,hσ,hann⟩ := annulus_bound c C (zero_le_one.trans hc)
  let σ₀ := min σ 1
  have hp₀ : 0 < σ₀ := lt_min hσ one_pos
  have hδ := dataThreshold_range h₀ h₁ hc hp₀
  choose Cann ha hA using hann
  have hC := extensionConstant_ge hc
  refine ⟨σ₀,tameSequence B Cann,Cann,hp₀,min_le_right _ _,
    fun j _ => tameSequence_pos hB ha j,ha,hδ,lt_of_lt_of_le (by norm_num) hC,?_⟩
  intro d hd
  have hd' : d.δ ≤ ENNReal.ofReal δ₀ :=
    hd.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd.le
  rw [ENNReal.toReal_ofReal hδ.1.le] at hr
  have hr₁ := hr.trans hδ.2
  have hrσ : d.δ.toReal ≤ σ :=
    hr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨_,hs,hm⟩ := seed_small he hp h.sizes.threshold_pos hfree hd'
  obtain ⟨⟨w⟩,hb⟩ := hpath d hd'
  have hl : ‖w.z‖ + ‖J w.y‖ ≤ C * d.δ.toReal := low_bound h b hm hs
  have hz : ‖w.z‖ ≤ C * d.δ.toReal :=
    (le_add_of_nonneg_right (norm_nonneg (J w.y))).trans hl
  have hu (m : ℕ) := hA m w hr₁ hrσ hz
  exact ⟨w, ⟨geometric h b w hm, low_estimates w hc hl, tame w hB ha hb hu,
    annular w hC ha hu⟩, fun _ _ => Subsingleton.elim _ _⟩

/-- **Theorem 42.12**. Only the fixed choices are parameters. In particular
the existence of the free estimate, the inverse, the admissible residual
bounds and the selected solution is discharged here. -/
theorem single_extension (c : Choices) :
    ∃ (K : ℝ) (M : ℕ → ℝ) (s : Param → Correction) (ε CP : ℝ),
      Estimates c K M ∧ Branch c K M s ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < CP ∧
      0 < smallness ε CP (threshold τ K M) ∧ 1 ≤ lowConstant K CP M ∧ 1 ≤ supConstant ∧
      ExtensionBounds c s (smallness ε CP (threshold τ K M)) (lowConstant K CP M) := by
  obtain ⟨K,M,h⟩ := estimates_exist c
  obtain ⟨s,b⟩ := branch_exists h
  obtain ⟨ε,CP,L,he,he',hp,_,hf⟩ := free c
  exact ⟨K,M,s,ε,CP,h,b,he,he',hp,smallness_pos he hp h.sizes.threshold_pos,
    le_max_left _ _,supConstant_ge_one,extension h b he he' hp hf⟩

end Curvature.Extension.Classical
