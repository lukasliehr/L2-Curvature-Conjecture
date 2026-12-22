import Curvature.Geometry.ComparableCoordinates
import Curvature.Measure.CoordinateDensity.Differential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Buffer cutoff profiles

Definition `st:fd093-1:profiles` and Lemma `st:fd093-1:profile-bounds`. The profile is a
quotient of two translates of `exp(-1/s)` whose sum is positive. It is constant off
`[1,4]`, so its derivatives have compact support and are bounded.
-/

open Filter MeasureTheory Set Manifold Metric
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Buffer

open Sobolev (axis classicalGradient)
open CoordinateDensity (differentialLength)

/-- The profile `β`. -/
def profile (s : ℝ) : ℝ :=
  expNegInvGlue (4 - s) / (expNegInvGlue (4 - s) + expNegInvGlue (s - 1))

theorem profile_pos (s : ℝ) : 0 < expNegInvGlue (4 - s) + expNegInvGlue (s - 1) := by
  rcases lt_or_ge s 4 with h | h
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (by linarith))

theorem profile_smooth : ContDiff ℝ ∞ profile := by
  have h₁ : ContDiff ℝ ∞ fun s : ℝ => expNegInvGlue (4 - s) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have h₂ : ContDiff ℝ ∞ fun s : ℝ => expNegInvGlue (s - 1) :=
    expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  exact h₁.div (h₁.add h₂) fun s => (profile_pos s).ne'

theorem profile_mem (s : ℝ) : profile s ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (expNegInvGlue.nonneg _) (profile_pos s).le,
    (div_le_one (profile_pos s)).mpr (le_add_of_nonneg_right (expNegInvGlue.nonneg _))⟩

theorem profile_one {s : ℝ} (hs : s ≤ 1) : profile s = 1 := by
  have h := profile_pos s
  rw [profile,expNegInvGlue.zero_of_nonpos (by linarith : s - 1 ≤ 0),add_zero] at *
  exact div_self h.ne'

theorem profile_zero {s : ℝ} (hs : 4 ≤ s) : profile s = 0 := by
  rw [profile,expNegInvGlue.zero_of_nonpos (by linarith : 4 - s ≤ 0),zero_div]

/-- Every derivative of positive order vanishes off `[1,4]`. -/
theorem profile_deriv_zero (j : ℕ) {s : ℝ} (hs : s ∉ Icc (1:ℝ) 4) :
    iteratedDeriv (j + 1) profile s = 0 := by
  have hc : ∃ c : ℝ, profile =ᶠ[𝓝 s] fun _ => c := by
    rcases lt_or_ge s 1 with h | h
    · exact ⟨1,by filter_upwards [Iio_mem_nhds h] with r hr using profile_one (le_of_lt hr)⟩
    · have h' : 4 < s := not_le.mp fun h' => hs ⟨h,h'⟩
      exact ⟨0,by filter_upwards [Ioi_mem_nhds h'] with r hr using profile_zero (le_of_lt hr)⟩
  obtain ⟨c,hc⟩ := hc
  rw [hc.iteratedDeriv_eq,iteratedDeriv_const]
  simp

/-- The numbers `b_j`. -/
def bound (j : ℕ) : ℝ := ⨆ s, |iteratedDeriv j profile s|

/-- The suprema are finite. -/
theorem bound_bdd (j : ℕ) : BddAbove (range fun s => |iteratedDeriv (j + 1) profile s|) := by
  have hc : Continuous (iteratedDeriv (j + 1) profile) :=
    profile_smooth.continuous_iteratedDeriv _ (by exact_mod_cast le_top)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1:ℝ) 4) hc.continuousOn
  refine ⟨max C 0,?_⟩
  rintro _ ⟨s,rfl⟩
  by_cases hs : s ∈ Icc (1:ℝ) 4
  · exact (hC s hs).trans (le_max_left _ _)
  · dsimp only
    rw [profile_deriv_zero j hs,abs_zero]
    exact le_max_right _ _

theorem deriv_le (s : ℝ) : |deriv profile s| ≤ bound 1 := by
  have h : |iteratedDeriv 1 profile s| ≤ bound 1 := le_ciSup (bound_bdd 0) s
  rwa [iteratedDeriv_one] at h

theorem second_le (s : ℝ) : |iteratedDeriv 2 profile s| ≤ bound 2 := le_ciSup (bound_bdd 1) s

theorem bound_nonneg (j : ℕ) : 0 ≤ bound j := Real.iSup_nonneg fun _ => abs_nonneg _

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ, X)

variable {c d : ℝ}

/-- The radial cutoff `χ_{c,d}`. -/
def cutoff (c d : ℝ) (x : X) : ℝ := profile (1 + 3 * (‖x‖ ^ 2 - c ^ 2) / (d ^ 2 - c ^ 2))

theorem cutoff_smooth (c d : ℝ) : ContDiff ℝ ∞ (cutoff c d) :=
  profile_smooth.comp (contDiff_const.add
    ((contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)).div_const _))

theorem cutoff_mem (c d : ℝ) (x : X) : cutoff c d x ∈ Icc (0:ℝ) 1 := profile_mem _

theorem gap_pos (hc : 0 < c) (hd : c < d) : 0 < d ^ 2 - c ^ 2 := by nlinarith

theorem cutoff_one (hc : 0 < c) (hd : c < d) {x : X} (hx : x ∈ closedBall (0:X) c) :
    cutoff c d x = 1 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hx) 2
  refine profile_one ?_
  have : 3 * (‖x‖ ^ 2 - c ^ 2) / (d ^ 2 - c ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (gap_pos hc hd).le
  linarith

theorem cutoff_zero (hc : 0 < c) (hd : c < d) {x : X} (hx : d ≤ ‖x‖) : cutoff c d x = 0 := by
  have h := pow_le_pow_left₀ (hc.trans hd).le hx 2
  refine profile_zero ?_
  have : 3 ≤ 3 * (‖x‖ ^ 2 - c ^ 2) / (d ^ 2 - c ^ 2) := by
    rw [le_div_iff₀ (gap_pos hc hd)]
    linarith
  linarith

theorem cutoff_support (hc : 0 < c) (hd : c < d) :
    tsupport (cutoff c d) ⊆ closedBall (0:X) d :=
  closure_minimal (fun x hx => by
    rw [mem_closedBall_zero_iff]
    exact le_of_not_ge fun h => hx (cutoff_zero hc hd h)) isClosed_closedBall

theorem cutoff_compact (hc : 0 < c) (hd : c < d) : HasCompactSupport (cutoff c d) :=
  (isCompact_closedBall (0:X) d).of_isClosed_subset (isClosed_tsupport _) (cutoff_support hc hd)

theorem cutoff_fderiv (c d : ℝ) (x v : X) : fderiv ℝ (cutoff c d) x v =
    deriv profile (1 + 3 * (‖x‖ ^ 2 - c ^ 2) / (d ^ 2 - c ^ 2)) *
      (6 * inner ℝ x v / (d ^ 2 - c ^ 2)) := by
  have h₁ : HasFDerivAt (fun x : X => 1 + 3 * (‖x‖ ^ 2 - c ^ 2) / (d ^ 2 - c ^ 2))
      ((d ^ 2 - c ^ 2)⁻¹ • (3:ℝ) • (2:ℝ) • innerSL ℝ x) x := by
    have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (c ^ 2)).const_mul 3).mul_const
      (d ^ 2 - c ^ 2)⁻¹
    refine (h.const_add 1).congr_fderiv ?_
    ext v
    simp
  have h₂ := ((profile_smooth.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x h₁
  rw [show cutoff c d = profile ∘ fun x : X => 1 + 3 * (‖x‖ ^ 2 - c ^ 2) / (d ^ 2 - c ^ 2) from rfl,
    h₂.fderiv]
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply]
  ring

/-- The Euclidean length of the gradient. -/
theorem cutoff_gradient (hc : 0 < c) (hd : c < d) (x : X) :
    ‖classicalGradient (cutoff c d) x‖ ≤ 6 * d * bound 1 / (d ^ 2 - c ^ 2) := by
  have hp := gap_pos hc hd
  set r := deriv profile (1 + 3 * (‖x‖ ^ 2 - c ^ 2) / (d ^ 2 - c ^ 2)) with hr
  have he : classicalGradient (cutoff c d) x = (r * (6 / (d ^ 2 - c ^ 2))) • x := by
    ext j
    change fderiv ℝ (cutoff c d) x (axis j) = _ * x j
    rw [cutoff_fderiv,← hr,show inner ℝ x (axis j) = x j from
      (EuclideanSpace.inner_single_right j 1 x).trans (by simp)]
    ring
  rw [he,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (div_pos (by norm_num) hp)]
  rcases le_or_gt ‖x‖ d with h | h
  · have hm := mul_le_mul (deriv_le (1 + 3 * (‖x‖ ^ 2 - c ^ 2) / (d ^ 2 - c ^ 2))) h
      (norm_nonneg x) (bound_nonneg 1)
    rw [← hr] at hm
    calc |r| * (6 / (d ^ 2 - c ^ 2)) * ‖x‖ = 6 / (d ^ 2 - c ^ 2) * (|r| * ‖x‖) := by ring
      _ ≤ 6 / (d ^ 2 - c ^ 2) * (bound 1 * d) :=
          mul_le_mul_of_nonneg_left hm (div_pos (by norm_num) hp).le
      _ = _ := by ring
  · have hs : 1 + 3 * (‖x‖ ^ 2 - c ^ 2) / (d ^ 2 - c ^ 2) ∉ Icc (1:ℝ) 4 := fun hs => by
      have h2 := pow_lt_pow_left₀ h (hc.trans hd).le two_ne_zero
      have : 3 < 3 * (‖x‖ ^ 2 - c ^ 2) / (d ^ 2 - c ^ 2) := by
        rw [lt_div_iff₀ hp]
        linarith
      linarith [hs.2]
    have h0 : r = 0 := by
      have h := profile_deriv_zero 0 hs
      rwa [zero_add,iteratedDeriv_one] at h
    rw [h0,abs_zero,zero_mul,zero_mul]
    have := bound_nonneg 1
    have := hc.trans hd
    positivity

/-- The gradient bound for a metric comparable to the Euclidean one. -/
theorem cutoff_length (hc : 0 < c) (hd : c < d) {g : BilinearField I X} (hg : IsRiemannian I g)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (h : MetricWeights.Comparable g Λ) (x : X) :
    differentialLength g (cutoff c d) x ≤ 6 * √Λ * d * bound 1 / (d ^ 2 - c ^ 2) := by
  have h₁ := (CoordinateDensity.covector_bounds hg hΛ h x (fderiv ℝ (cutoff c d) x)).2
  have h₂ : ∑ i, ‖fderiv ℝ (cutoff c d) x (axis i)‖ ^ 2 =
      ‖classicalGradient (cutoff c d) x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  rw [h₂] at h₁
  rw [differentialLength,mvfderiv,mfderiv_eq_fderiv]
  calc _ ≤ √(Λ * ‖classicalGradient (cutoff c d) x‖ ^ 2) := Real.sqrt_le_sqrt h₁
    _ = √Λ * ‖classicalGradient (cutoff c d) x‖ := by
        rw [Real.sqrt_mul (zero_le_one.trans hΛ),Real.sqrt_sq (norm_nonneg _)]
    _ ≤ √Λ * (6 * d * bound 1 / (d ^ 2 - c ^ 2)) :=
        mul_le_mul_of_nonneg_left (cutoff_gradient hc hd x) (Real.sqrt_nonneg _)
    _ = _ := by ring

end Curvature.Optical.Buffer
