import Curvature.Heat.Dilation
import Mathlib.Analysis.SpecialFunctions.Exp
import Curvature.Heat.Profile.Existence

/-!
# Compact profiles on the positive half-line

The scalar functions in Definition 22.22 (`st:heat-b:profiles`).
All functions are extended by zero to the line. The topological
support is compact and contained in the open half-line.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Heat

structure Profile (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  compact : HasCompactSupport ρ
  support : tsupport ρ ⊆ Time

namespace Profile

def dilate (ρ : ℝ → ℝ) (j : ℤ) (s : ℝ) := 4^j * ρ (4^j*s)
open scoped Classical in
def start (ρ : ℝ → ℝ) := if ρ = 0 then 1 else sInf (tsupport ρ)
def mass (ρ : ℝ → ℝ) := ∫ s in Time, |ρ s|
def transform (ρ : ℝ → ℝ) (z : ℝ) := ∫ s in Time, ρ s * Real.exp (-(s*z))
def low (n : ℝ → ℝ) := transform n
def high (n : ℝ → ℝ) (z : ℝ) := low n z - low n (4*z)
def previous (n : ℝ → ℝ) (s : ℝ) := (1/4) * n (s/4)
def band (n : ℝ → ℝ) (s : ℝ) := n s - previous n s

variable {ρ n : ℝ → ℝ} {N : ℕ}

theorem zero : start 0 = 1 ∧ dilate 0 = 0 ∧ transform 0 = 0 := by
  refine ⟨by simp [start],funext fun j => funext fun s => ?_,funext fun z => ?_⟩ <;>
    simp [dilate,transform]

theorem least (h : Profile ρ) (hne : ρ ≠ 0) : IsLeast (tsupport ρ) (start ρ) := by
  have hn : (tsupport ρ).Nonempty := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    exact ⟨x,subset_tsupport _ hx⟩
  rw [start,if_neg hne]
  exact ⟨IsCompact.sInf_mem h.compact hn,fun _ hy => csInf_le (IsCompact.bddBelow h.compact) hy⟩

theorem positive (h : Profile ρ) : 0 < start ρ := by
  by_cases hn : ρ = 0
  · rw [hn,zero.1]; exact zero_lt_one
  exact h.support (h.least hn).1

theorem integrable (h : Profile ρ) : IntegrableOn ρ Time :=
  (h.smooth.continuous.integrable_of_hasCompactSupport h.compact).integrableOn

theorem absolute (h : Profile ρ) : IntegrableOn (fun s => |ρ s|) Time :=
  h.integrable.abs

theorem transform_integrable (h : Profile ρ) {z : ℝ} (hz : 0 ≤ z) :
    IntegrableOn (fun s => ρ s * Real.exp (-(s*z))) Time := by
  refine h.absolute.mono' (h.smooth.continuous.mul
    (Real.continuous_exp.comp (continuous_id.mul (continuous_const (y := z))).neg)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (le_of_lt hs) hz)))

theorem dilation (h : Profile ρ) (j : ℤ) :
    IntegrableOn (dilate ρ j) Time ∧ (∫ s in Time, |dilate ρ j s|) = mass ρ := by
  have hp : (0:ℝ) < 4^j := by positivity
  refine ⟨(time_dilation_on h.integrable hp).1,?_⟩
  simpa only [dilate,abs_mul,abs_of_pos hp,smul_eq_mul,mass] using
    (time_dilation_on h.absolute hp).2

theorem band_support (h : Moments N n) :
    tsupport (band n) ⊆ tsupport n ∪ (fun s : ℝ => 4*s) '' tsupport n := by
  have hc : IsCompact (tsupport n) := h.compact
  apply closure_minimal _ (hc.union (hc.image (continuous_const.mul continuous_id))).isClosed
  intro x hx
  by_contra hn
  have h₁ : n x = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hn (.inl hz))
  have h₂ : n (x/4) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => hn (.inr ⟨_,hz,by change 4*(x/4)=x; ring⟩))
  exact hx (by simp [band,previous,h₁,h₂])

theorem support_window (h : Moments N n) : tsupport (band n) ⊆ Ioo 1 8 := by
  intro x hx
  rcases band_support h hx with hy|⟨y,hy,rfl⟩
  · exact ⟨(h.support hy).1,(h.support hy).2.trans (by norm_num)⟩
  obtain ⟨hl,hu⟩ := h.support hy
  exact ⟨by linarith,by linarith⟩

theorem band_profile (h : Moments N n) : Profile (band n) := by
  have hc : IsCompact (tsupport n) := h.compact
  refine ⟨h.smooth.sub (contDiff_const.mul (h.smooth.comp (contDiff_id.div_const _))),?_,?_⟩
  · exact (hc.union (hc.image (continuous_const.mul continuous_id))).of_isClosed_subset
      (isClosed_tsupport _) (band_support h)
  exact fun _ hx => lt_trans (by norm_num) (support_window h hx).1

theorem interval (h : Profile ρ) (s : ℝ) :
    IntegrableOn (fun t => |ρ t|) (Ioo 0 s) :=
  h.absolute.mono_set Ioo_subset_Ioi_self

theorem previous_eq (n : ℝ → ℝ) : dilate n (-1) = previous n := by
  ext s
  simp [dilate,previous,div_eq_mul_inv,mul_comm]

theorem difference (n : ℝ → ℝ) (j : ℤ) (s : ℝ) :
    dilate (band n) j s = dilate n j s - dilate n (j-1) s := by
  have he : (4:ℝ)^(j-1) = 4^j / 4 := by rw [zpow_sub₀ (by norm_num : (4:ℝ) ≠ 0),zpow_one]
  rw [dilate,dilate,dilate,band,previous,he,show (4:ℝ)^j / 4 * s = 4^j*s/4 by ring]
  ring

end Profile

theorem Moments.profile {n : ℝ → ℝ} {N : ℕ} (h : Moments N n) : Profile n :=
  ⟨h.smooth,h.compact,fun _ hx => lt_trans (by norm_num) (h.support hx).1⟩

end Curvature.Heat
