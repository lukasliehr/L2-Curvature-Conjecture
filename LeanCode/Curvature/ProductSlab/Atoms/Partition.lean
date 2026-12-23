import Curvature.Strichartz.Parametrix.Pieces

/-!
# Homogeneous bands

The spectral part of Definition `st:fm163-1:bands`. For a homogeneous partition ψ and a function f
with `λ²f ∈ L²(dξ)` the band `f_p = ψ(2^{-p}λ)f` vanishes off the shell `2^{p-1} ≤ λ ≤ 2^{p+1}`. The
positive inner radius gives `‖f_p‖₂ ≤ 2^{2-2p}‖λ²f_p‖₂`, and the finite volume of the shell gives
the `L¹` bound.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.FixedPhase

open Angular (Space)
open Strichartz (Annular Profile)

/-- A smooth function `ψ : [0,∞) → [0,1]` supported in `[1/2,2]` with `Σ_pψ(2^{-p}λ) = 1` for
`λ > 0`. -/
structure Partition where
  cut : ℝ → ℝ
  smooth : ContDiffOn ℝ ∞ cut (Ici 0)
  range : ∀ r, 0 ≤ r → cut r ∈ Icc (0:ℝ) 1
  support : ∀ r, 0 ≤ r → r ∉ Icc (1/2:ℝ) 2 → cut r = 0
  sum : ∀ r, 0 < r → HasSum (fun p : ℤ => cut ((2:ℝ) ^ (-p) * r)) 1

/-- The function `λ²f`. -/
def weighted (f : Space → ℂ) (ξ : Space) : ℂ := ((‖ξ‖ ^ 2 : ℝ) : ℂ) * f ξ

/-- The shell `Z_p = {2^{p-1} ≤ λ ≤ 2^{p+1}}`. -/
def shell (p : ℤ) : Set Space := {ξ | ‖ξ‖ ∈ Icc ((2:ℝ) ^ (p-1)) (2 ^ (p+1))}

theorem shell_measurable (p : ℤ) : MeasurableSet (shell p) := measurable_norm measurableSet_Icc

theorem shell_volume (p : ℤ) : volume (shell p) < ⊤ :=
  (measure_mono fun _ hξ => mem_closedBall_zero_iff.mpr hξ.2).trans_lt
    (measure_closedBall_lt_top (x := (0 : Space)) (r := 2 ^ (p+1)))

theorem measurable_of_weighted {f : Space → ℂ} (h : AEStronglyMeasurable (weighted f) volume) :
    AEStronglyMeasurable f volume := by
  have hm : Measurable fun ξ : Space => (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_norm.pow_const 2).inv
  refine (hm.aestronglyMeasurable.mul h).congr ?_
  filter_upwards [Measure.ae_ne volume (0 : Space)] with ξ hξ
  have h' : (‖ξ‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  rw [Pi.mul_apply,weighted,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ h',Complex.ofReal_one,
    one_mul]

namespace Partition

/-- The homogeneous partition of Definition `st:improve2B:pieces`. -/
def ofProfile (P : Profile) : Partition where
  cut := P.band
  smooth := P.band_smooth.contDiffOn
  range r _ := P.band_range r
  support r _ h := by
    rcases not_and_or.mp h with h | h
    · exact P.band_low (not_le.mp h).le
    · exact P.band_high (not_le.mp h).le
  sum _ h := P.partition_homogeneous h

instance : Inhabited Partition := ⟨ofProfile .standard⟩

variable (ψ : Partition) (f : Space → ℂ) (p : ℤ)

/-- The cutoff at the frequency `2^p`. -/
def scaled (r : ℝ) : ℝ := ψ.cut ((2:ℝ) ^ (-p) * r)

/-- The band `f_p = ψ(2^{-p}λ)f`. -/
def piece (ξ : Space) : ℂ := (ψ.scaled p ‖ξ‖ : ℂ) * f ξ

/-- The band mass `b_p = ‖λ²f_p‖₂`. -/
def mass : ℝ≥0∞ := eLpNorm (weighted (ψ.piece f p)) 2 volume

theorem ofProfile_piece (P : Profile) : (ofProfile P).piece f p = P.piece f p := rfl

variable {f p}

theorem scaled_range {r : ℝ} (hr : 0 ≤ r) : ψ.scaled p r ∈ Icc (0:ℝ) 1 :=
  ψ.range _ (mul_nonneg (zpow_pos two_pos _).le hr)

theorem scaled_zero {r : ℝ} (hr : 0 ≤ r) (h : r ∉ Icc ((2:ℝ) ^ (p-1)) (2 ^ (p+1))) :
    ψ.scaled p r = 0 := by
  have hp : (0:ℝ) < 2 ^ p := zpow_pos two_pos p
  refine ψ.support _ (mul_nonneg (zpow_pos two_pos _).le hr) fun h' => h ?_
  rw [zpow_neg,← div_eq_inv_mul] at h'
  rw [zpow_sub₀ two_ne_zero,zpow_add₀ two_ne_zero,zpow_one]
  constructor
  · have := (le_div_iff₀ hp).mp h'.1
    linarith
  · have := (div_le_iff₀ hp).mp h'.2
    linarith

/-- The band vanishes off the shell. -/
theorem piece_zero {ξ : Space} (h : ξ ∉ shell p) : ψ.piece f p ξ = 0 := by
  rw [piece,ψ.scaled_zero (norm_nonneg ξ) h,Complex.ofReal_zero,zero_mul]

theorem scaled_continuous : Continuous fun ξ : Space => (ψ.scaled p ‖ξ‖ : ℂ) :=
  Complex.continuous_ofReal.comp (ψ.smooth.continuousOn.comp_continuous
    (continuous_const.mul continuous_norm)
      fun ξ => mul_nonneg (zpow_pos two_pos _).le (norm_nonneg ξ))

theorem scaled_norm (ξ : Space) : ‖(ψ.scaled p ‖ξ‖ : ℂ)‖ ≤ 1 := by
  have h := ψ.scaled_range (p := p) (norm_nonneg ξ)
  rw [Complex.norm_real,Real.norm_of_nonneg h.1]
  exact h.2

theorem piece_measurable (hf : Measurable f) : Measurable (ψ.piece f p) :=
  ψ.scaled_continuous.measurable.mul hf

theorem piece_congr {f' : Space → ℂ} (h : f =ᵐ[volume] f') :
    ψ.piece f p =ᵐ[volume] ψ.piece f' p := by
  filter_upwards [h] with ξ hξ
  rw [piece,piece,hξ]

/-- The bands sum to f away from the origin. -/
theorem piece_sum {ξ : Space} (hξ : ξ ≠ 0) : HasSum (fun p => ψ.piece f p ξ) (f ξ) := by
  have h := (Complex.hasSum_ofReal.mpr (ψ.sum ‖ξ‖ (norm_pos_iff.mpr hξ))).mul_right (f ξ)
  rwa [Complex.ofReal_one,one_mul] at h

theorem weighted_piece (ξ : Space) :
    weighted (ψ.piece f p) ξ = (ψ.scaled p ‖ξ‖ : ℂ) * weighted f ξ :=
  mul_left_comm _ _ _

/-- `‖λ²f_p‖₂ ≤ ‖λ²f‖₂`. -/
theorem mass_le : ψ.mass f p ≤ eLpNorm (weighted f) 2 volume :=
  eLpNorm_mono fun ξ => by
    rw [weighted_piece,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ψ.scaled_norm ξ)

/-- `‖f_p‖₂ ≤ 2^{2-2p}b_p`. -/
theorem piece_two : eLpNorm (ψ.piece f p) 2 volume ≤
    ENNReal.ofReal ((2:ℝ) ^ (2-2*p)) * ψ.mass f p := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun ξ => ?_) 2
  by_cases h : ξ ∈ shell p
  · rw [weighted,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    have h₁ : ((2:ℝ) ^ (p-1)) ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (zpow_pos two_pos _).le h.1 2
    have h₂ : (2:ℝ) ^ (2-2*p) * ((2:ℝ) ^ (p-1)) ^ 2 = 1 := by
      rw [← zpow_natCast,← zpow_mul,← zpow_add₀ two_ne_zero]
      push_cast
      rw [show 2 - 2 * p + (p - 1) * 2 = 0 by ring,zpow_zero]
    exact h₂.symm.le.trans (mul_le_mul_of_nonneg_left h₁ (zpow_pos two_pos _).le)
  · rw [ψ.piece_zero h,norm_zero]
    exact mul_nonneg (zpow_pos two_pos _).le (norm_nonneg _)

variable (h : MemLp (weighted f) 2 volume)
include h

theorem mass_lt : ψ.mass f p < ⊤ := ψ.mass_le.trans_lt h.2

theorem piece_memLp : MemLp (ψ.piece f p) 2 volume :=
  ⟨ψ.scaled_continuous.aestronglyMeasurable.mul (measurable_of_weighted h.1),
    ψ.piece_two.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ψ.mass_lt h))⟩

/-- `‖f_p‖₁ ≤ |Z_p|^{1/2}‖f_p‖₂`. -/
theorem piece_one : eLpNorm (ψ.piece f p) 1 volume ≤
    volume (shell p) ^ (1/2:ℝ) * eLpNorm (ψ.piece f p) 2 volume := by
  have hs : Function.support (ψ.piece f p) ⊆ shell p := fun ξ hξ => by
    by_contra h'
    exact hξ (ψ.piece_zero h')
  have h' := eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
    ((ψ.piece_memLp (p := p) h).1.restrict (s := shell p))
  rw [eLpNorm_restrict_eq_of_support_subset hs,eLpNorm_restrict_eq_of_support_subset hs,
    Measure.restrict_apply_univ,mul_comm] at h'
  refine h'.trans_eq ?_
  norm_num

/-- The band is annular, so it is integrable with all its moments. -/
theorem annular : Annular (ψ.piece f p) :=
  .of_memLp (ψ.piece_memLp h) (zpow_pos two_pos _) (zpow_lt_zpow_right₀ one_lt_two (by omega))
    fun _ hξ => ψ.piece_zero hξ

end Partition

end Curvature.ProductSlab.FixedPhase
