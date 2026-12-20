import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-!
# The scalar cutoff for finite propagation

Proposition 18.8, `sc:wave:finite-propagation` (part04.tex, lines 528–540).
The positive rational branch and the constant branch meet with derivative
zero. This also takes care of points on the moving cone boundary.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace Curvature.Wave

def coneProfile (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else z ^ 2 / (1 + z ^ 2)

def coneProfileDeriv (z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else 2 * z / (1 + z ^ 2) ^ 2

theorem coneProfile_nonneg (z : ℝ) : 0 ≤ coneProfile z := by
  unfold coneProfile
  split <;> positivity

theorem coneProfile_le_one (z : ℝ) : coneProfile z ≤ 1 := by
  unfold coneProfile
  split
  · exact zero_le_one
  · exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)

theorem coneProfileDeriv_nonneg (z : ℝ) : 0 ≤ coneProfileDeriv z := by
  unfold coneProfileDeriv
  split
  · exact le_rfl
  · rename_i h
    have := lt_of_not_ge h
    positivity

private theorem hasDerivAt_rational (z : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2 / (1 + x ^ 2)) (2 * z / (1 + z ^ 2) ^ 2) z := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
    simpa using! (hasDerivAt_id z).pow 2
  have hd : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * z) z := h.const_add _
  have hq := h.div hd (by positivity)
  rw [show 2 * z * (1 + z ^ 2) - z ^ 2 * (2 * z) = 2 * z by ring] at hq
  exact hq

theorem coneProfile_hasDerivAt (z : ℝ) : HasDerivAt coneProfile (coneProfileDeriv z) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [coneProfileDeriv, if_pos hz.le]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz] with x hx
    exact if_pos (le_of_lt hx)
  · have h₁ : HasDerivWithinAt coneProfile 0 (Iic 0) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr
        (fun _ hx => if_pos hx) (if_pos le_rfl)
    have h₂ : HasDerivWithinAt coneProfile 0 (Ici 0) 0 := by
      have h := hasDerivAt_rational 0
      norm_num at h
      refine h.hasDerivWithinAt.congr ?_ (by simp [coneProfile])
      intro x hx
      rcases (show 0 ≤ x from hx).eq_or_lt with rfl | hx
      · simp [coneProfile]
      · exact if_neg hx.not_ge
    simpa [coneProfileDeriv, hasDerivWithinAt_univ] using h₁.union h₂
  · rw [coneProfileDeriv, if_neg hz.not_ge]
    refine (hasDerivAt_rational z).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with x hx
    exact if_neg (not_le_of_gt hx)

theorem continuous_coneProfile : Continuous coneProfile :=
  continuous_iff_continuousAt.mpr fun z => (coneProfile_hasDerivAt z).continuousAt

theorem continuous_coneProfileDeriv : Continuous coneProfileDeriv := by
  have hc : Continuous (fun z : ℝ => 2 * z / (1 + z ^ 2) ^ 2) :=
    (continuous_const.mul continuous_id).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2) (fun z => by dsimp; positivity)
  exact Continuous.if_le continuous_const hc continuous_id continuous_const
    (by intro x hx; simp [show x = 0 from hx])

theorem contDiff_coneProfile : ContDiff ℝ 1 coneProfile := by
  refine contDiff_one_iff_deriv.mpr ⟨fun z => (coneProfile_hasDerivAt z).differentiableAt, ?_⟩
  rw [show deriv coneProfile = coneProfileDeriv from funext fun z =>
    (coneProfile_hasDerivAt z).deriv]
  exact continuous_coneProfileDeriv

theorem tendsto_coneProfile : Tendsto coneProfile atTop (𝓝 1) := by
  have ht : Tendsto (fun z : ℝ => 1 + z ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop two_ne_zero)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp ht)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  simp only [coneProfile, if_neg hz.not_ge, Function.comp_apply]
  have hden : 1 + z ^ 2 ≠ 0 := by positivity
  field_simp
  ring

end Curvature.Wave
