import Curvature.Exterior.Scale

/-!
# Model and column scales

Step 1 of `st:fd094-1:comparison`. The dyadic cutoff and the smallness
threshold are fixed before the amplitude, the time and the centre.
-/

open Metric Set
noncomputable section

namespace Curvature.Exterior.ModelScales

open Einstein (SpatialVector)

def threshold (K δ C₀ C₁ : ℝ) :=
  min 1 (min ((1/δ) * K)⁻¹ (400 * K * (1 + C₀ + C₁))⁻¹)

def column (δ R : ℝ) := (1/δ) / lengthScale R

variable {K δ C₀ C₁ τ R RIn η S a : ℝ}

theorem threshold_mem (hK : 1 ≤ K) (hδ : 0 < δ) (h₀ : 0 < C₀) (h₁ : 0 < C₁) :
    threshold K δ C₀ C₁ ∈ Ioc (0 : ℝ) 1 :=
  ⟨by unfold threshold; positivity, min_le_left _ _⟩

/-- Quantitative bounds for the model and for each rescaled time column. -/
structure Bounds (K δ C₀ C₁ τ R η S a : ℝ) : Prop where
  radius : 8 ≤ R
  column_mem : column δ R ∈ Ioc 0 (min (1/32) (τ/4))
  time : S / lengthScale R ∈ Ioc 0 (1 / lengthScale R)
  scale : 1 / lengthScale R = column δ R * δ
  width : (S / lengthScale R) / column δ R ∈ Ioc 0 δ
  small : K * η ≤ 1
  amplitude : a ∈ Icc (0 : ℝ) 1
  acceleration : column δ R * lengthScale R * K * η ≤ 1
  metric : C₀ * a ≤ 1/400
  derivative : 2 * C₁ * a ≤ 1

private theorem bounds (hK : 1 ≤ K) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (h₀ : 0 < C₀) (h₁ : 0 < C₁) (hτ : 0 < τ) (hR : 8 ≤ R)
    (hcut : 16 * (1/δ) * max 32 (4/τ) ≤ R)
    (hη : η ∈ Icc 0 (threshold K δ C₀ C₁)) (hS : S ∈ Ioc (0 : ℝ) 1)
    (ha : a ∈ Icc 0 (K * η)) : Bounds K δ C₀ C₁ τ R η S a := by
  have hd := hδ.1
  have hℓ := scale_pos (show 0 < R by linarith)
  have hρ : 0 < column δ R := div_pos (by positivity) hℓ
  have hu : column δ R ≤ min (1/32) (τ/4) := by
    unfold column
    rw [le_min_iff, div_le_iff₀ hℓ, div_le_iff₀ hℓ, lengthScale]
    have hmax : 0 ≤ 16 * (1/δ) := by positivity
    have hleft := (mul_le_mul_of_nonneg_left (le_max_left 32 (4/τ)) hmax).trans hcut
    have hright := (mul_le_mul_of_nonneg_left (le_max_right 32 (4/τ)) hmax).trans hcut
    rw [← mul_div_assoc, div_le_iff₀ hτ] at hright
    exact ⟨by linarith only [hleft], by linarith only [hright]⟩
  have he : 1 / lengthScale R = column δ R * δ := by
    rw [column, div_mul_eq_mul_div, div_mul_cancel₀ _ hd.ne']
  have hs := div_pos hS.1 hℓ
  have ht := div_le_div_of_nonneg_right hS.2 hℓ.le
  have hw : (S / lengthScale R) / column δ R ≤ δ :=
    (div_le_iff₀ hρ).mpr (ht.trans_eq (he.trans (mul_comm _ _)))
  have hmin := (le_min_iff.mp (le_min_iff.mp hη.2).2)
  have hacc : 1 / δ * K * η ≤ 1 := by
    rw [mul_comm _ η, ← le_div_iff₀ (by positivity : 0 < 1 / δ * K), one_div]
    exact hmin.1
  have hk : K * η ≤ 1 := by
    rw [mul_assoc, one_div, inv_mul_le_iff₀ hd, mul_one] at hacc
    exact hacc.trans hδ.2
  have hc : (1 + C₀ + C₁) * (K * η) ≤ 1/400 := by
    have h := (le_div_iff₀ (by positivity : 0 < 400 * K * (1 + C₀ + C₁))).mp
      (show η ≤ 1 / (400 * K * (1 + C₀ + C₁)) by rw [one_div]; exact hmin.2)
    linarith only [h]
  have hb (c : ℝ) (hle : c ≤ 1 + C₀ + C₁) : c * a ≤ 1/400 :=
    (mul_le_mul hle ha.2 ha.1 (by positivity)).trans hc
  refine ⟨hR, ⟨hρ, hu⟩, ⟨hs, ht⟩, he, ⟨div_pos hs hρ, hw⟩, hk, ⟨ha.1, ha.2.trans hk⟩,
    ?_, hb C₀ (by linarith), ?_⟩
  · rw [column, div_mul_cancel₀ _ hℓ.ne']
    exact hacc
  · linarith only [hb C₁ (by linarith)]

/-- The radius is chosen once for the whole family of inputs. -/
theorem choose (hK : 1 ≤ K) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (h₀ : 0 < C₀) (h₁ : 0 < C₁) (hτ : 0 < τ) (hIn : 8 ≤ RIn) :
    threshold K δ C₀ C₁ ∈ Ioc (0 : ℝ) 1 ∧
    ∃ j₀ : ℕ, max RIn (16 * (1/δ) * max 32 (4/τ)) ≤ radius j₀ ∧
      ∀ R ≥ radius j₀, ∀ η ∈ Icc 0 (threshold K δ C₀ C₁), ∀ S ∈ Ioc (0 : ℝ) 1,
        ∀ a ∈ Icc 0 (K * η), Bounds K δ C₀ C₁ τ R η S a := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max RIn (16 * (1/δ) * max 32 (4/τ)))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨threshold_mem hK hδ.1 h₀ h₁, j, hj.le, fun R hR η hη S hS a ha => ?_⟩
  have hm := max_le_iff.mp (hj.le.trans hR)
  exact bounds hK hδ h₀ h₁ hτ (hIn.trans hm.1) hm.2 hη hS ha

variable {c y : SpatialVector}

/-- The two extreme centre radii are included. Strictness comes from
the open ball in the model data. -/
theorem shell_bounds (hR : 0 < R) (hc : c ∈ buffer R 0)
    (hy : y ∈ ball (0 : SpatialVector) 2) :
    ‖R⁻¹ • c + (1/16 : ℝ) • y‖ ∈ Ioo (1/2 : ℝ) (23/8) := by
  have hcentre : ‖R⁻¹ • c‖ ∈ Icc (5/8 : ℝ) (11/4) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mem_Icc,
      le_inv_mul_iff₀ hR, inv_mul_le_iff₀ hR]
    norm_num [buffer] at hc
    constructor <;> linarith
  have hv : ‖(1/16 : ℝ) • y‖ < 2/16 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [mem_ball, dist_zero_right] at hy
    linarith
  have hl : ‖R⁻¹ • c‖ - ‖(1/16 : ℝ) • y‖ ≤ ‖R⁻¹ • c + (1/16 : ℝ) • y‖ := by
    simpa using norm_sub_norm_le (R⁻¹ • c) (-((1/16 : ℝ) • y))
  exact ⟨by linarith only [hl, hcentre.1, hv],
    by linarith only [norm_add_le (R⁻¹ • c) ((1/16 : ℝ) • y), hcentre.2, hv]⟩

theorem shell_mem (hR : 0 < R) (hc : c ∈ buffer R 0)
    (hy : y ∈ ball (0 : SpatialVector) 2) :
    R⁻¹ • c + (1/16 : ℝ) • y ∈ shell := by
  have h := shell_bounds hR hc hy
  exact ⟨h.1.le, h.2.le.trans (by norm_num)⟩

theorem shell_scale (hR : 0 < R) (c y : SpatialVector) :
    R • (R⁻¹ • c + (1/16 : ℝ) • y) = c + lengthScale R • y := by
  rw [smul_add, smul_inv_smul₀ hR.ne', smul_smul, lengthScale, mul_one_div]

end Curvature.Exterior.ModelScales
