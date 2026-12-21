import Curvature.Einstein.EndWaves.Transfer.Equation

/-!
# Compact coefficient bounds for the differentiated equation

Lemma 27.40. The coefficient constant is chosen from the compact
metric region, before the time, the solution or the multiplier.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves.Transfer

open Sobolev (axis)
open Iteration (Domain)
open Reduction (State E Op A₀ A decode)

structure Cost (Λ C : ℝ) : Prop where
  one : 1 ≤ C
  solved : StateEquation.C₁ Λ ≤ C
  space : ∀ z, decode z ∈ Filled.K Λ → ∀ j, ‖A z j‖ ≤ C
  timeD : ∀ z, decode z ∈ Filled.K Λ → ‖fderiv ℝ A₀ z‖ ≤ C
  spaceD : ∀ z, decode z ∈ Filled.K Λ → ∀ j, ‖fderiv ℝ (fun w => A w j) z‖ ≤ C
  source : ∀ z, decode z ∈ Filled.K Λ → ‖StateEquation.T z‖ ≤ C
  sourceD : ∀ z, decode z ∈ Filled.K Λ → ∀ q, ‖fderiv ℝ StateEquation.T z q‖ ≤ C * ‖q‖

variable {Λ C : ℝ}

private theorem smooth_cost (hΛ : 1 ≤ Λ) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} (hf : ContDiffOn ℝ ∞ f Reduction.domain) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, decode z ∈ Filled.K Λ →
      ‖f z‖ ≤ B ∧ ∀ q, ‖fderiv ℝ f z q‖ ≤ B * ‖q‖ := by
  let R := Filled.region hΛ
  obtain ⟨B,hB⟩ := (Reduction.region_compact R).exists_bound_of_continuousOn
    (hf.continuousOn.mono (Reduction.region_subset R))
  obtain ⟨D,hD⟩ := (Reduction.region_compact R).exists_bound_of_continuousOn (f := fderiv ℝ f)
    ((hf.continuousOn_fderiv_of_isOpen Reduction.domain_open
      (by simp)).mono (Reduction.region_subset R))
  exact ⟨max 0 (max B D),le_max_left _ _,fun z hz =>
    ⟨(hB z hz).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (fderiv ℝ f z).le_of_opNorm_le
        ((hD z hz).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩⟩

theorem cost_exists (hΛ : 1 ≤ Λ) : ∃ C : ℝ, Cost Λ C := by
  obtain ⟨B,hB,hb⟩ := smooth_cost hΛ StateEquation.T_smooth
  obtain ⟨D,hD,hd⟩ := smooth_cost hΛ Reduction.A₀_smooth
  choose F hF hf using fun j => smooth_cost hΛ (Reduction.A_smooth j)
  let C := 1 + |StateEquation.C₁ Λ| + B + D + ∑ j, F j
  have hs : 0 ≤ ∑ j, F j := Finset.sum_nonneg fun j _ => hF j
  have h₀ : 1 ≤ C := by unfold C; linarith [abs_nonneg (StateEquation.C₁ Λ)]
  have h₁ : B ≤ C := by unfold C; linarith [abs_nonneg (StateEquation.C₁ Λ)]
  have h₂ : D ≤ C := by unfold C; linarith [abs_nonneg (StateEquation.C₁ Λ)]
  have h₃ (j) : F j ≤ C :=
    (Finset.single_le_sum (f := F) (fun k _ => hF k) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (by positivity))
  refine ⟨C,h₀,?_,fun z hz j => ((hf j z hz).1).trans (h₃ j),?_,?_,
    fun z hz => (hb z hz).1.trans h₁,fun z hz q =>
      ((hb z hz).2 q).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))⟩
  · unfold C
    linarith [le_abs_self (StateEquation.C₁ Λ)]
  · exact fun z hz => (ContinuousLinearMap.opNorm_le_bound _ hD (hd z hz).2).trans h₂
  · exact fun z hz j => (ContinuousLinearMap.opNorm_le_bound _ (hF j) (hf j z hz).2).trans (h₃ j)

namespace Cost
variable (hc : Cost Λ C)
include hc

theorem nonneg : 0 ≤ C := zero_le_one.trans hc.one

theorem variation_bound {z : E} (hz : decode z ∈ Filled.K Λ)
    (q : E) (U V D : State) (Y : StateEquation.Gradient) (hq : ‖q‖ ≤ ‖U‖)
    (hd : ‖D‖ ≤ ‖Y‖) (hv : ‖V‖ ≤ StateEquation.C₁ Λ * (‖Y‖ + ‖U‖^2)) :
    ‖variation z q U V D Y‖ ≤ (6+C) * C * (‖U‖ * (‖Y‖ + ‖U‖^2)) := by
  have hc₀ := hc.nonneg
  let B := C * ‖U‖ * (‖Y‖ + ‖U‖^2)
  have he : ‖Y‖ ≤ ‖Y‖ + ‖U‖^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hl : ‖StateEquation.T z U D‖ ≤ B :=
    (StateEquation.T z).le_of_opNorm₂_le_of_le (hc.source _ hz) le_rfl (hd.trans he)
  have hr : ‖StateEquation.T z D U‖ ≤ B :=
    ((StateEquation.T z).le_of_opNorm₂_le_of_le (hc.source _ hz) (hd.trans he)
      le_rfl).trans_eq (mul_right_comm _ _ _)
  have dq : ‖fderiv ℝ StateEquation.T z q‖ ≤ C * ‖U‖ :=
    (hc.sourceD _ hz q).trans
      (mul_le_mul_of_nonneg_left hq hc₀)
  have ht : ‖fderiv ℝ StateEquation.T z q U U‖ ≤ B := by
    refine ((fderiv ℝ StateEquation.T z q).le_of_opNorm₂_le_of_le dq le_rfl le_rfl).trans ?_
    rw [mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
  have dt : ‖fderiv ℝ A₀ z q‖ ≤ C * ‖U‖ :=
    ((fderiv ℝ A₀ z).le_of_opNorm_le (hc.timeD _ hz) q).trans
      (mul_le_mul_of_nonneg_left hq hc₀)
  have ht' : ‖fderiv ℝ A₀ z q V‖ ≤ C * B := by
    have hv' := hv.trans (mul_le_mul_of_nonneg_right hc.solved (by positivity))
    exact ((fderiv ℝ A₀ z q).le_of_opNorm_le dt V).trans
      ((mul_le_mul_of_nonneg_left hv' (by positivity)).trans_eq (by unfold B; ring))
  have hj (j : Fin 3) : ‖fderiv ℝ (fun w => A w j) z q (Y j)‖ ≤ B := by
    have hq' := ((fderiv ℝ (fun w => A w j) z).le_of_opNorm_le (hc.spaceD _ hz j) q).trans
      (mul_le_mul_of_nonneg_left hq hc₀)
    exact ((fderiv ℝ (fun w => A w j) z q).le_of_opNorm_le hq' (Y j)).trans
      (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le Y j).trans he) (by positivity))
  unfold variation
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hl ((norm_add_le _ _).trans (add_le_add hr ht)))) ht'))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hj j))).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold B
  push_cast
  ring

end Cost
end Curvature.Einstein.EndWaves.Transfer
