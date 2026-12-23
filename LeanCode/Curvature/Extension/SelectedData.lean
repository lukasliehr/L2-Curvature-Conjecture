import Curvature.Extension.Classical

/-!
# Small selected data for the extension

Definition 42.8 (`st:fm053-2:selected-data`). The auxiliary bounds,
selection, and thresholds are fixed together, before the admissible
input. The selected data inequalities are weak inequalities. The
strict hypothesis at the final threshold will be used separately for
the Cartesian reference data.
-/

open Filter MeasureTheory Metric Set Curvature.Extension.Selection
open scoped ENNReal ContDiff
noncomputable section

namespace Curvature.Extension.Classical
open Boundary Low Residual Final
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

/-- One set of choices realizing both the low selection theorem and
the single all-orders extension theorem. The seed lies strictly inside
the ball of the selection for data strictly below the threshold. -/
structure Setup (c : Choices) where
  K : ℝ
  M : ℕ → ℝ
  s : Param → Correction
  ε : ℝ
  CP : ℝ
  estimates : Estimates c K M
  branch : Branch c K M s
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  CP_pos : 0 < CP
  low : ∀ d : Data, d.δ ≤ ENNReal.ofReal (smallness ε CP (threshold τ K M)) →
    Properties c d s (threshold τ K M) (lowConstant K CP M) supConstant
  seed : ∀ d : Data, d.δ < ENNReal.ofReal (smallness ε CP (threshold τ K M)) →
    ‖d.seedClass c‖ < threshold τ K M
  σ : ℝ
  Ctame : ℕ → ℝ
  Cann : ℕ → ℝ
  σ_range : σ ∈ Ioc (0:ℝ) 1
  tame_pos : ∀ j, 2 ≤ j → 0 < Ctame j
  ann_pos : ∀ m, 0 < Cann m
  conclusion : ∀ d : Data, d.δ < ENNReal.ofReal (dataThreshold
      (smallness ε CP (threshold τ K M)) (lowConstant K CP M) σ) →
    ∃! w : Fields c d s, Conclusion w (extensionConstant (lowConstant K CP M)) Ctame Cann

variable {c : Choices}

theorem setup_exists (c : Choices) : Nonempty (Setup c) := by
  obtain ⟨K,M,h⟩ := estimates_exist c
  obtain ⟨s,b⟩ := branch_exists h
  obtain ⟨ε,CP,L,he,he',hp,_,hf⟩ := free c
  obtain ⟨σ,Ct,Ca,hσ,hσ',ht,ha,_,_,hc⟩ := extension h b he he' hp hf
  have ht₀ := h.sizes.threshold_pos
  refine ⟨⟨K,M,s,ε,CP,h,b,he,he',hp,(low_properties h b he hp hf).2.2.2,fun d hd => ?_,
    σ,Ct,Ca,⟨hσ,hσ'⟩,ht,ha,hc⟩⟩
  have hr := (ENNReal.toReal_lt_toReal d.δ_finite.ne ENNReal.ofReal_ne_top).mpr hd
  rw [ENNReal.toReal_ofReal (smallness_pos he hp ht₀).le] at hr
  refine (seed_small he hp ht₀ hf hd.le).2.1.trans_lt ?_
  rw [mul_comm]
  exact (lt_div_iff₀ hp).mp (hr.trans_le (min_le_right _ _))

namespace Setup

variable (S : Setup c)

abbrev δ₀ := smallness S.ε S.CP (threshold τ S.K S.M)
abbrev C_low := lowConstant S.K S.CP S.M
abbrev δ_star := dataThreshold S.δ₀ S.C_low S.σ

theorem δ₀_pos : 0 < S.δ₀ :=
  smallness_pos S.ε_pos S.CP_pos S.estimates.sizes.threshold_pos

theorem C_low_ge : 1 ≤ S.C_low := le_max_left _ _

theorem δ_star_range : S.δ_star ∈ Ioc (0:ℝ) 1 :=
  dataThreshold_range S.δ₀_pos ((min_le_left _ _).trans S.ε_le) S.C_low_ge S.σ_range.1

end Setup

/-- The factor 4 is C_A and the factor 1 is C_J. -/
structure SelectedData (S : Setup c) where
  input : Data
  small : input.δ ≤ ENNReal.ofReal S.δ₀
  margin : supConstant * S.C_low * input.δ.toReal ≤ (2 * 4 * 1 : ℝ)⁻¹

namespace SelectedData

variable {S : Setup c} (D : SelectedData S)

abbrev seed := D.input.seedClass c
abbrev z := selectedCorrection c D.input S.s
abbrev joined := J (selectedInput c D.input S.s)
abbrev source := F (selectedInput c D.input S.s)

theorem properties : Properties c D.input S.s (threshold τ S.K S.M) S.C_low supConstant :=
  S.low D.input D.small

/-- The smooth fields representing this very choice of seed and residual. -/
def fields : Fields c D.input S.s :=
  Classical.choice (Boundary.fields S.estimates S.branch D.properties.1)

theorem selected : D.z = Selection.selected S.s D.seed ∧
    D.z = Radial.Q c.transition 0 D.source ∧
    SmoothPair D.joined (fun x => D.fields.g x - eSym) D.fields.k ∧
    RepresentsY D.source D.fields.f :=
  ⟨rfl,D.fields.equation,D.fields.joined_rep,D.fields.f_rep⟩

theorem pointwise : D.fields.Pointwise := D.fields.pointwise

end SelectedData

end Curvature.Extension.Classical
