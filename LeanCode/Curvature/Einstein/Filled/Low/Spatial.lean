import Curvature.Einstein.Filled.Initial
import Curvature.Einstein.IntegralOrder

/-!
# Passing from bounded multipliers to the radial weight

The weighted energy part of Theorem 27.57 (`st:a15-wave:filled`).
The sign and the cutoff are chosen only after the common energy
constant. The estimates are homogeneous in the individual low size.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Filled.Low

open EndWaves.Transfer (Window Bound stateRow metricRow velocity
  pair W Z speed error Cutoff)
open Iteration (Domain size)
open Weighted (weight)
open Weights (truncated truncated_bounds truncated_deriv truncated_pos truncated_smooth)
open Sobolev (classicalGradient)

def difference (g : X → Sym 4) (t : ℝ) := metricRow g t - fun _ => entryEquiv 4 eta

structure Base (T M : ℝ) (g : X → Sym 4) : Prop where
  nonneg : 0 ≤ M
  low : ∀ t ∈ Icc (-T) T, size 2 (stateRow g t) ≤ M
  metric : Bound 2 (weight⁻¹ • difference g 0) M
  slope : Bound 2 (weight • EndWaves.Transfer.gradient g 0) M

def Energy (Λ L C : ℝ) : Prop :=
  ∀ {T : ℝ} {g : X → Sym 4}, Window Λ L T g →
    ∀ p : Domain → ℝ, Cutoff p →
    ∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ t ∈ Icc 0 T,
      Z p g (σ*t) ≤ C * (Z p g 0 + ∫ s in (0:ℝ)..t, error p g (σ*s))

variable {T t Λ L C M R : ℝ} {g : X → Sym 4} (h : Window Λ L T g) (d : Base T M g)
local notation "I" => Icc (-T) T

theorem cutoff (hr : 1 ≤ R) : Cutoff (truncated R) := by
  refine ⟨truncated_smooth R,⟨R,fun x => ?_⟩,⟨1,truncated_deriv hr⟩⟩
  rw [Real.norm_of_nonneg (truncated_pos _ _).le]
  exact (truncated_bounds hr x).2.trans (min_le_right _ _)

include h d

theorem state_two (ht : t ∈ I) : Bound 2 (stateRow g t) M :=
  (Bound.unweighted (h.state_mem ht)).mono (d.low t ht)

theorem gradient_two (ht : t ∈ I) : Bound 2 (EndWaves.Transfer.gradient g t) (3*M) := by
  apply Bound.gradient _ (by norm_num)
  intro j
  have ha : Weighted.degree (Mixed.unitIndex j) ≤ 2 := by simp
  have he := Weighted.derivative_classical
    (((h.state_smooth ht).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn
      (s := (⊤ : Weighted.Region))) ha
  have hb := Weighted.partial_le_unweightedNorm ⊤ (stateRow g t) ha
  rw [eLpNorm_congr_ae he,Weighted.vol_top,Mixed.derivs_axis,Weighted.coordinateDirections_unit] at hb
  exact ⟨⟨(h.component_smooth ht _).continuous.aestronglyMeasurable,
      hb.trans_lt (h.state_mem ht).2⟩,
    (ENNReal.toReal_mono (h.state_mem ht).2.ne hb).trans (d.low t ht)⟩

theorem error_two (hr : 1 ≤ R) (ht : t ∈ I) : error (truncated R) g t ≤ 4*M := by
  have hc := (state_two h d ht).norm.add (gradient_two h d ht).norm (by norm_num)
  refine (hc.estimate (g := speed (truncated R) • pair g t) (fun x => ?_)).trans_eq (by ring)
  rw [Pi.smul_apply',norm_smul,speed,norm_norm]
  refine (mul_le_of_le_one_left (norm_nonneg _) (truncated_deriv hr x)).trans ?_
  refine le_trans ?_ (Real.le_norm_self _)
  change ‖pair g t x‖ ≤ ‖stateRow g t x‖ + ‖EndWaves.Transfer.gradient g t x‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖stateRow g t x‖ ^ 2 + ‖EndWaves.Transfer.gradient g t x‖ ^ 2 ≤ _
  nlinarith [mul_nonneg (norm_nonneg (stateRow g t x)) (norm_nonneg (EndWaves.Transfer.gradient g t x))]

theorem spatial_cut (hc : Energy Λ L C) (hC : 1 ≤ C) (hr : 1 ≤ R) (ht : t ∈ I) :
    Bound 2 (truncated R • EndWaves.Transfer.gradient g t) (5*C*M) := by
  have hp := cutoff hr
  have hi : Z (truncated R) g 0 ≤ M := by
    refine d.slope.estimate (g := truncated R • EndWaves.Transfer.gradient g 0) fun x => ?_
    rw [Pi.smul_apply',Pi.smul_apply',norm_smul,norm_smul,
      Real.norm_of_nonneg (truncated_pos _ _).le,Real.norm_of_nonneg (Weighted.weight_pos _).le]
    exact mul_le_mul_of_nonneg_right ((truncated_bounds hr x).2.trans (min_le_left _ _))
      (norm_nonneg _)
  have he {σ s : ℝ} (hσ : σ = -1 ∨ σ = 1) (hs : s ∈ Icc 0 T) :
      Z (truncated R) g (σ*s) ≤ 5*C*M := by
    have hh := Iteration.Energy.maps (T := T) hσ
    have hm : ContinuousOn (fun u => error (truncated R) g (σ*u)) (Icc 0 s) :=
      (h.error_cont hp).comp (continuous_const.mul continuous_id).continuousOn
        (fun _ hu => hh (Icc_subset_Icc_right hs.2 hu))
    have hb : (∫ u in (0:ℝ)..s, error (truncated R) g (σ*u)) ≤ 4*M := by
      rw [(Wave.interval_bounds hs.1 _).2.1]
      refine (integral_order hm (g := fun _ => 4*M) continuousOn_const
        (fun _ hu => error_two h d hr (hh (Icc_subset_Icc_right hs.2 hu)))).trans ?_
      rw [integral_constant hs.1]
      exact mul_le_of_le_one_left (mul_nonneg (by norm_num) d.nonneg) (hs.2.trans h.short)
    exact (hc h _ hp _ hσ s hs).trans ((mul_le_mul_of_nonneg_left (add_le_add hi hb)
      (zero_le_one.trans hC)).trans_eq (by ring))
  refine ⟨h.weighted_mem hp ht,?_⟩
  change Z (truncated R) g t ≤ _
  rcases le_total 0 t with hl | hl
  · simpa only [one_mul] using he (σ := 1) (.inr rfl) (s := t) ⟨hl,ht.2⟩
  · simpa only [neg_one_mul,neg_neg] using he (σ := -1) (.inl rfl) (s := -t)
      ⟨neg_nonneg.mpr hl,neg_le.mp ht.1⟩

theorem spatial_weight (hc : Energy Λ L C) (hC : 1 ≤ C) (ht : t ∈ I) :
    Bound 2 (weight • EndWaves.Transfer.gradient g t) (5*C*M) := by
  let R := fun n : ℕ => (n:ℝ)+1
  have hr (n) : 1 ≤ R n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h' (n) := spatial_cut h d hc hC (hr n) ht
  obtain ⟨hm,hb⟩ := weight_limit_enorm (m := fun n => truncated (R n))
    (H := ENNReal.ofReal (5*C*M)) ENNReal.ofReal_lt_top
    (fun x => (Weights.truncated_tendsto x).comp hR) (fun n => (h' n).mem) (fun n => (h' n).enorm)
  exact ⟨hm,ENNReal.toReal_le_of_le_ofReal (h' 0).nonneg hb⟩

theorem weighted_six (hc : Energy Λ L C) (hC : 1 ≤ C) (ht : t ∈ I) :
    Bound 6 (weight • stateRow g t) (Sobolev.S₃ * (5*C+1) * M) := by
  have he := Bound.weighted_six (h.state_smooth ht) (state_two h d ht)
    (spatial_weight h d hc hC ht)
  exact he.mono (by ring_nf; exact le_rfl)

end Curvature.Einstein.Filled.Low
