import Curvature.Optical.NormalizedPhase.CutCharts.Coordinates
import Curvature.Strategy.Provisional.Background
import Mathlib.MeasureTheory.Function.Floor

/-!
# A dyadic majorant in space and in the label planes

For `st:a28-optical-prefix:tails`. Given `Σ 2^{3j}a_j² < ∞` and `u_j = a_{j-1} + a_j + a_{j+1}`,
the function `H` of the radius is one on `[0,2^N)` and `u_j` on `[2^j,2^{j+1})` for `j ≥ N`. It is
Borel, bounded and tends to zero. Its square is integrable over any measure for which the sublevel
sets `{ρ < 2^j}` of the radius have measure at most `M2^{3j}`, with a bound which depends on `M`,
`N` and the sum only. This covers `ℝ³` and, uniformly in the level `z`, the planes with the radius
`(z² + |y|²)^{1/2}`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strategy.Provisional.Tails

open Angular (Space)
open Optical.NormalizedPhase (join join_norm)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {a u : ℕ → ℝ} {N : ℕ}

/-! ### Three neighbours -/

/-- The sum over the neighbouring annuli. -/
def three (a : ℕ → ℝ) (j : ℕ) : ℝ := a (j-1) + a j + a (j+1)

theorem summable_three (ha : Summable fun j : ℕ => 2^(3*j) * a j^2) :
    Summable fun j : ℕ => 2^(3*j) * three a j^2 := by
  have h₁ : Summable fun j : ℕ => 2^(3*j) * a (j+1)^2 :=
    (((summable_nat_add_iff 1).mpr ha).mul_left (1/8)).congr fun j => by ring
  have h₂ : Summable fun j : ℕ => 2^(3*j) * a (j-1)^2 :=
    (summable_nat_add_iff 1).mp ((ha.mul_left 8).congr fun j => by
      rw [Nat.add_sub_cancel]
      ring)
  refine .of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (((h₂.add ha).add h₁).mul_left 3)
  have h : three a j^2 ≤ 3 * (a (j-1)^2 + a j^2 + a (j+1)^2) := by
    unfold three
    nlinarith [sq_nonneg (a (j-1) - a j),sq_nonneg (a j - a (j+1)),sq_nonneg (a (j-1) - a (j+1))]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

/-- The terms of a convergent weighted sum of squares are bounded and tend to zero. -/
theorem tendsto_of_summable (hu : Summable fun j : ℕ => 2^(3*j) * u j^2) :
    Tendsto u atTop (𝓝 0) := by
  have h : Tendsto (fun j => u j^2) atTop (𝓝 0) :=
    squeeze_zero (fun j => sq_nonneg _)
      (fun j => le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ one_le_two))
      hu.tendsto_atTop_zero
  refine tendsto_zero_iff_abs_tendsto_zero _ |>.mpr ?_
  have k := h.sqrt
  rw [Real.sqrt_zero] at k
  exact k.congr fun j => Real.sqrt_sq_eq_abs _

/-! ### The profile -/

/-- One on `[0,2^N)` and `u_j` on `[2^j,2^{j+1})` for `j ≥ N`. -/
def profile (N : ℕ) (u : ℕ → ℝ) (r : ℝ) : ℝ := if r < 2^N then 1 else u (Nat.log 2 ⌊r⌋₊)

theorem profile_core {r : ℝ} (hr : r < 2^N) : profile N u r = 1 := if_pos hr

/-- Radii beyond the core lie in one dyadic piece. -/
theorem profile_piece {r : ℝ} (hr : 2^N ≤ r) :
    ∃ j, N ≤ j ∧ 2^j ≤ r ∧ r < 2^(j+1) ∧ profile N u r = u j := by
  have h₀ : 0 ≤ r := (by positivity : (0:ℝ) ≤ 2^N).trans hr
  have h₁ : 2^N ≤ ⌊r⌋₊ := Nat.le_floor (by exact_mod_cast hr)
  have h₂ : ⌊r⌋₊ ≠ 0 := (lt_of_lt_of_le (by positivity) h₁).ne'
  refine ⟨Nat.log 2 ⌊r⌋₊,Nat.le_log_of_pow_le one_lt_two h₁,?_,?_,if_neg hr.not_gt⟩
  · refine le_trans ?_ (Nat.floor_le h₀)
    exact_mod_cast Nat.pow_log_le_self 2 h₂
  · exact_mod_cast (Nat.floor_lt h₀).mp (Nat.lt_pow_succ_log_self one_lt_two _)

theorem profile_measurable : Measurable (profile N u) :=
  .ite measurableSet_Iio measurable_const
    ((measurable_from_nat (f := fun n => u (Nat.log 2 n))).comp Nat.measurable_floor)

theorem profile_nonneg (hu : ∀ j, N ≤ j → 0 ≤ u j) (r : ℝ) : 0 ≤ profile N u r := by
  by_cases hr : r < 2^N
  · exact (profile_core hr).symm ▸ zero_le_one
  · obtain ⟨j,hj,-,-,h⟩ := profile_piece (u := u) (not_lt.mp hr)
    exact h ▸ hu j hj

/-- The profile is bounded. -/
theorem profile_bounded (hu : Tendsto u atTop (𝓝 0)) : ∃ B : ℝ, 1 ≤ B ∧ ∀ r, profile N u r ≤ B := by
  obtain ⟨B,hB⟩ := hu.bddAbove_range
  refine ⟨max 1 B,le_max_left _ _,fun r => ?_⟩
  unfold profile
  split_ifs
  · exact le_max_left _ _
  · exact (hB (mem_range_self _)).trans (le_max_right _ _)

/-- The profile tends to zero at infinity. -/
theorem profile_small (hu : Tendsto u atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ r, R ≤ r → profile N u r ≤ ε := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hu.eventually (eventually_le_nhds hε))
  refine ⟨2^(max N J),fun r hr => ?_⟩
  obtain ⟨j,-,-,hj,h⟩ :=
    profile_piece (u := u) ((pow_le_pow_right₀ one_le_two (le_max_left N J)).trans hr)
  rw [h]
  exact hJ j ((le_max_right N J).trans
    (Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).mp (hr.trans_lt hj))))

/-! ### Integrals -/

section Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ} {M : ℝ}

/-- The square of the profile is integrable for a radius with cubic growth. -/
theorem lintegral_profile (hρ : Measurable ρ) (hM : 0 ≤ M)
    (hμ : ∀ j : ℕ, μ {x | ρ x < 2^j} ≤ ENNReal.ofReal (M * 2^(3*j)))
    (hu : Summable fun j : ℕ => 2^(3*j) * u j^2) :
    ∫⁻ x, ENNReal.ofReal (profile N u (ρ x)^2) ∂μ ≤
      ENNReal.ofReal (M * (2^(3*N) + 8 * ∑' j, 2^(3*j) * u j^2)) := by
  have hm (j : ℕ) : MeasurableSet {x | ρ x < 2^j} := measurableSet_lt hρ measurable_const
  have hp (x : X) : ENNReal.ofReal (profile N u (ρ x)^2) ≤ {x | ρ x < 2^N}.indicator 1 x +
      ∑' j, {x | ρ x < 2^(j+1)}.indicator (fun _ => ENNReal.ofReal (u j^2)) x := by
    by_cases hx : ρ x < 2^N
    · rw [profile_core hx,indicator_of_mem (show x ∈ {x | ρ x < 2^N} from hx)]
      simp
    · obtain ⟨j,-,-,hj,h⟩ := profile_piece (u := u) (not_lt.mp hx)
      refine le_trans ?_ le_add_self
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum j)
      rw [indicator_of_mem (show x ∈ {x | ρ x < 2^(j+1)} from hj),h]
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_add_left (measurable_one.indicator (hm N)),lintegral_indicator_one (hm N),
    lintegral_tsum fun j => (measurable_const.indicator (hm (j+1))).aemeasurable]
  have h₁ : ∑' j, ∫⁻ x, {x | ρ x < 2^(j+1)}.indicator (fun _ => ENNReal.ofReal (u j^2)) x ∂μ ≤
      ENNReal.ofReal (M * (8 * ∑' j, 2^(3*j) * u j^2)) := by
    rw [← tsum_mul_left,← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg
      (fun j => by positivity) ((hu.mul_left 8).mul_left M)]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [lintegral_indicator_const (hm (j+1))]
    refine (mul_le_mul_right (hμ (j+1)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  refine (add_le_add (hμ N) h₁).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity)
    (mul_nonneg hM (mul_nonneg (by norm_num) (tsum_nonneg fun j => by positivity))),← mul_add]

end Integral

/-- The common bound for the integrals over `ℝ³` and over all label planes. -/
def massBound (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  4*Real.pi/3 * (2^(3*N) + 8 * ∑' j, 2^(3*j) * u j^2)

theorem massBound_nonneg : 0 ≤ massBound N u :=
  mul_nonneg (by positivity) (add_nonneg (by positivity)
    (mul_nonneg (by norm_num) (tsum_nonneg fun j => by positivity)))

/-- The integral over `ℝ³`. -/
theorem lintegral_space (hu : Summable fun j : ℕ => 2^(3*j) * u j^2) :
    ∫⁻ x : Space, ENNReal.ofReal (profile N u ‖x‖^2) ≤ ENNReal.ofReal (massBound N u) := by
  refine lintegral_profile measurable_norm (by positivity) (fun j => ?_) hu
  rw [show {x : Space | ‖x‖ < 2^j} = Metric.ball 0 (2^j) by ext; simp,
    (Background.ball_volume _ _).1,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg _ ?_)
  ring

/-- The integral over the label plane of level `z` for the radius `(z² + |y|²)^{1/2}`, bounded
uniformly in `z`. -/
theorem lintegral_plane (hu : Summable fun j : ℕ => 2^(3*j) * u j^2) (z : ℝ) :
    ∫⁻ y : R₂, ENNReal.ofReal (profile N u ‖join (z,y)‖^2) ≤ ENNReal.ofReal (massBound N u) := by
  have hc : Continuous fun y : R₂ => ‖join (z,y)‖ :=
    (join.continuous.comp (Continuous.prodMk_right z)).norm
  refine lintegral_profile hc.measurable (by positivity) (fun j => ?_) hu
  have hs : {y : R₂ | ‖join (z,y)‖ < 2^j} ⊆ Metric.ball 0 (2^j) := fun y hy => by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2 hy
    rw [join_norm]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine (measure_mono hs).trans ?_
  rw [EuclideanSpace.volume_ball_fin_two,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : ((2:ℝ)^j)^2 ≤ 2^(3*j) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have h₂ := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_right h₁ h₂.le,(by positivity : (0:ℝ) ≤ 2^(3*j))]

/-- A field which is pointwise at most `C` times the profile has an `L²` norm of at most `C` times
the root of the bound. -/
theorem eLpNorm_le_profile {X E : Type*} [MeasurableSpace X] {μ : Measure X} [TopologicalSpace E]
    [ContinuousENorm E] {f : X → E} {ρ : X → ℝ} {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hp : ∀ r, 0 ≤ profile N u r)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ENNReal.ofReal (C * profile N u (ρ x)))
    (h : ∫⁻ x, ENNReal.ofReal (profile N u (ρ x)^2) ∂μ ≤ ENNReal.ofReal K) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (C * √K) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
  have h₁ : ∫⁻ x, ‖f x‖ₑ^2 ∂μ ≤ ENNReal.ofReal (C^2 * K) := by
    have h₂ : ∫⁻ x, ‖f x‖ₑ^2 ∂μ ≤
        ∫⁻ x, ENNReal.ofReal (C^2) * ENNReal.ofReal (profile N u (ρ x)^2) ∂μ := by
      refine lintegral_mono_ae (hf.mono fun x hx => (pow_le_pow_left' hx 2).trans_eq ?_)
      rw [← ENNReal.ofReal_pow (mul_nonneg hC (hp _)),← ENNReal.ofReal_mul (sq_nonneg _),mul_pow]
    refine h₂.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_right h _
  refine (ENNReal.rpow_le_rpow h₁ (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.sqrt_eq_rpow,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hC]

end Curvature.Strategy.Provisional.Tails
