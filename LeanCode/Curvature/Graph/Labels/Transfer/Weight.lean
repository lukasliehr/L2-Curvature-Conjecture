import Curvature.Graph.Labels.Basic

/-!
# Comparing the single geometric weight with the label weights

On the end the two weights agree throughout the working domain.
The constants on compact charts only use the larger closed balls
in the fixed atlas. They are independent of the metric and of the
choice of chart at a point of overlap.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Labels

open Harmonic (X volumeMeasure)
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData chart_ae)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)

variable [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    (D : JacobiData Y)

theorem weight_bounded (β : ℝ) (j : ↥S.chosen) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ working S (some j),
      D.core.w ((label S (some j)).symm x) ^ β ≤ B := by
  have hc : Continuous (fun y => D.core.w y ^ β) :=
    D.core.w_smooth.continuous.rpow_const (fun y => .inl (D.core.w_pos y).ne')
  obtain ⟨B,hB⟩ := (compact_ball S j).bddAbove_image hc.continuousOn
  refine ⟨max 0 B,le_max_left _ _,fun x hx => le_trans ?_ (le_max_right _ _)⟩
  exact hB ⟨_,⟨x,ball_subset_closedBall (working_sub S (some j) hx),rfl⟩,rfl⟩

def weightCap (β : ℝ) : ℝ := 1 + ∑ j : ↥S.chosen, (weight_bounded S D β j).choose

theorem weightCap_ge (β : ℝ) : 1 ≤ weightCap S D β :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (weight_bounded S D β j).choose_spec.1)

variable (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)

include he hr in
theorem geometric_weight (β : ℝ) (i : Index S) {x : X} (hx : x ∈ working S i) :
    D.core.w ((label S i).symm x) ^ β ≤ weightCap S D β * weight S i x ^ β := by
  cases i with
  | none =>
    rw [end_weight S D he hr (working_sub S none hx)]
    exact le_mul_of_one_le_left (Real.rpow_nonneg
      (zero_le_one.trans (weight_one S none x)) _) (weightCap_ge S D β)
  | some j =>
    rw [weight,Real.one_rpow,mul_one]
    exact ((weight_bounded S D β j).choose_spec.2 x hx).trans
      ((Finset.single_le_sum (f := fun i => (weight_bounded S D β i).choose)
        (fun i _ => (weight_bounded S D β i).choose_spec.1)
        (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))

include he hr in
theorem geometric_product (β : ℝ) (i : Index S) (q : X → ℝ)
    {x : X} (hx : x ∈ working S i) :
    ‖D.core.w ((label S i).symm x) ^ β * q x‖ ≤
      weightCap S D β * ‖(patch S i).weighted β q x‖ := by
  change _ ≤ _ * ‖weight S i x ^ β * q x‖
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (D.core.w_pos _).le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (weight_one S i x)) _),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (geometric_weight S D he hr β i hx) (norm_nonneg _)

end Curvature.Graph.Labels
