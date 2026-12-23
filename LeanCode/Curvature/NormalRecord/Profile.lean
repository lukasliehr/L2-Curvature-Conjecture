import Curvature.Heat.Bands.Cutoff
import Curvature.ProductSlab.Atoms.Partition

/-!
# The frequency profile of the normal record

For `st:fd180-1:normal-record`. The homogeneous profile ψ is a `FixedPhase.Partition`: a smooth
function on `[0,∞)` with values in `[0,1]`, supported in `[1/2,2]`, whose dyadic dilates sum to one.
The bound by one follows from the sum. The radial restriction `θ(λ) = χ(λ,0)` of a Fourier cutoff
gives the example `ψ(λ) = θ(λ) - θ(2λ)` with its telescoping sums.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.NormalRecord

open Heat.Bands (Cutoff)
open ProductSlab.FixedPhase (Partition)
open Strichartz (Profile)

/-- A nonnegative smooth function on `(0,∞)` with support in `[1/2,2]` whose dyadic dilates sum to
one gives a homogeneous partition, after the extension by zero at zero. -/
theorem exists_partition {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (Ioi 0)) (h₀ : ∀ r, 0 < r → 0 ≤ ψ r)
    (hs : ∀ r, 0 < r → r ∉ Icc (1/2:ℝ) 2 → ψ r = 0)
    (h₁ : ∀ r, 0 < r → HasSum (fun p : ℤ => ψ ((2:ℝ) ^ (-p) * r)) 1) :
    ∃ P : Partition, P.cut 0 = 0 ∧ ∀ r, 0 < r → P.cut r = ψ r := by
  let f : ℝ → ℝ := fun r => if 0 < r then ψ r else 0
  have hf {r : ℝ} (hr : 0 < r) : f r = ψ r := if_pos hr
  have hf₀ {r : ℝ} (hr : r ≤ 0) : f r = 0 := if_neg hr.not_gt
  have hz {r : ℝ} (hr : r ∉ Icc (1/2:ℝ) 2) : f r = 0 := by
    rcases lt_or_ge 0 r with h | h
    · rw [hf h,hs r h hr]
    · exact hf₀ h
  refine ⟨⟨f,fun r _ => ?_,fun r hr => ?_,fun r _ h => hz h,fun r hr => ?_⟩,hf₀ le_rfl,fun r => hf⟩
  · rcases lt_or_ge (1/4) r with h | h
    · have h' : 0 < r := by linarith
      exact ((hψ.contDiffAt (Ioi_mem_nhds h')).congr_of_eventuallyEq
        ((lt_mem_nhds h').mono fun _ hx => hf hx)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq ((gt_mem_nhds
        (h.trans_lt (by norm_num : (1/4:ℝ) < 1/2))).mono fun x hx =>
          hz fun h => (h.1.trans_lt hx).false)).contDiffWithinAt
  · rcases hr.eq_or_lt with rfl | h
    · rw [hf₀ le_rfl]
      exact ⟨le_rfl,zero_le_one⟩
    · have h₂ := le_hasSum (h₁ r h) 0 fun p _ => h₀ _ (mul_pos (zpow_pos two_pos _) h)
      rw [neg_zero,zpow_zero,one_mul] at h₂
      rw [hf h]
      exact ⟨h₀ r h,h₂⟩
  · refine (h₁ r hr).congr_fun fun p => ?_
    exact hf (mul_pos (zpow_pos two_pos _) hr)

variable (C : Cutoff) {r : ℝ}

/-- The radial restriction `θ(λ) = χ(λ,0)` of a Fourier cutoff, with the value one at negative
arguments. -/
def radialProfile : Profile where
  θ r := C.χ (max r 0)
  smooth := by
    refine contDiff_iff_contDiffAt.mpr fun r => ?_
    rcases lt_or_ge 0 r with h | h
    · exact C.profile.contDiffAt.congr_of_eventuallyEq
        ((lt_mem_nhds h).mono fun x hx => congrArg C.χ (max_eq_left (le_of_lt hx)))
    · refine (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
        ((gt_mem_nhds (h.trans_lt one_pos)).mono fun x hx => ?_)
      exact C.profile_one (le_max_right _ _) (max_le (le_of_lt hx) zero_le_one)
  antitone a b h := C.antitone (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 h)
  one r h := C.profile_one (le_max_right _ _) (max_le h zero_le_one)
  zero r h := C.profile_zero (h.trans (le_max_left _ _))

theorem radialProfile_eq (hr : 0 ≤ r) : (radialProfile C).θ r = C.χ r :=
  congrArg C.χ (max_eq_left hr)

/-- The profile `ψ(λ) = θ(λ) - θ(2λ)` of a Fourier cutoff. -/
def radialPartition : Partition := .ofProfile (radialProfile C)

theorem radialPartition_cut (hr : 0 ≤ r) : (radialPartition C).cut r = C.χ r - C.χ (2*r) := by
  change (radialProfile C).θ r - (radialProfile C).θ (2*r) = _
  rw [radialProfile_eq C hr,radialProfile_eq C (mul_nonneg zero_le_two hr)]

/-- The function θ is nonincreasing, one through radius one and zero from radius two. Hence ψ is
nonnegative with support in `[1/2,2]`. -/
theorem radialPartition_range (hr : 0 ≤ r) : C.χ (2*r) ≤ C.χ r ∧
    0 ≤ (radialPartition C).cut r ∧ (r ∉ Icc (1/2:ℝ) 2 → (radialPartition C).cut r = 0) :=
  ⟨C.antitone hr (mul_nonneg zero_le_two hr) (by linarith),((radialPartition C).range r hr).1,
    (radialPartition C).support r hr⟩

/-- The sum from `-j` to `j` telescopes. -/
theorem radialPartition_sum (j : ℕ) (hr : 0 ≤ r) :
    ∑ p ∈ Finset.Icc (-(j:ℤ)) j, (radialPartition C).cut ((2:ℝ) ^ (-p) * r) =
      C.χ ((2:ℝ) ^ (-(j:ℤ)) * r) - C.χ ((2:ℝ) ^ (j+1) * r) := by
  refine ((radialProfile C).telescope_symm j r).trans ?_
  rw [radialProfile_eq C (mul_nonneg (zpow_nonneg zero_le_two _) hr),
    radialProfile_eq C (mul_nonneg (pow_nonneg zero_le_two _) hr)]

/-- The symmetric partial sums are eventually equal to one at each `λ > 0`. -/
theorem radialPartition_eventually (hr : 0 < r) : ∀ᶠ j : ℕ in atTop,
    ∑ p ∈ Finset.Icc (-(j:ℤ)) j, (radialPartition C).cut ((2:ℝ) ^ (-p) * r) = 1 := by
  have h₁ : ∀ᶠ j : ℕ in atTop, r ≤ (2:ℝ) ^ j :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop r
  have h₂ : ∀ᶠ j : ℕ in atTop, r⁻¹ ≤ (2:ℝ) ^ j :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop r⁻¹
  filter_upwards [h₁,h₂] with j hj hj'
  have hp : (0:ℝ) < 2 ^ j := pow_pos two_pos j
  rw [radialPartition_sum C j hr.le,C.profile_one (mul_nonneg (zpow_nonneg zero_le_two _) hr.le),
    C.profile_zero,sub_zero]
  · have h := mul_le_mul_of_nonneg_right hj' hr.le
    rw [inv_mul_cancel₀ hr.ne'] at h
    rw [pow_succ]
    linarith
  · rw [zpow_neg,zpow_natCast,inv_mul_le_iff₀ hp,mul_one]
    exact hj

end Curvature.NormalRecord
