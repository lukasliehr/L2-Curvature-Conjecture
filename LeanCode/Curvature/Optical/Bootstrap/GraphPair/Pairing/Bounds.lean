import Curvature.Optical.Bootstrap.GraphPair.Pairing.Basic

/-!
# Bounds and transposition for the area pairing

For step 3 of `st:fd113-1:graph-pair`, test against the inverse
of the negative shift at the same time. The adjoints of the two
inverses identify the pairing on physical H¹ inputs.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.GraphPair

open Sharp (X Cutoff)
open Massive (W₁ block₁ clifford₁ Strong)
open Massive.Graph (Models read read_le unread_le)
open Sobolev (L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)

variable {C : Cutoff} {p : Profiles} {K₀ h η s L : ℝ} (A : SmallFace C p K₀ h η s)
    (M : ∀ t, Models block₁ (A.family.slice t) L)

local notation "X₂" => L2Class 2 W₁
local notation "V" => Hs 1 2 W₁
local notation "P" => A.family.slice

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

theorem dual_le (t : Time s) (z : X₂) :
    ‖dual A M t z‖ ≤ 6 * ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro φ
  rw [dual_apply]
  have hφ : ‖(read (P t)).symm (minus A M t φ)‖ ≤ 2 * (3/2 * ‖φ‖) :=
    (unread_le (P t) _).trans (mul_le_mul_of_nonneg_left
      ((minus_strong A M).bound t φ) (by norm_num))
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul hφ (unread_le (P t) z) (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem dual_lower (t : Time s) (z : X₂) :
    ‖z‖ ≤ 8 * ‖dual A M t z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have h₁ := read_le (P t) ((read (P t)).symm z)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h₁
  have h₂ := ((dual A M t z).le_opNorm ((minus A M t).symm z)).trans
    (mul_le_mul_of_nonneg_left ((minusInverse_strong A M).bound t z) (norm_nonneg _))
  rw [dual_apply,ContinuousLinearEquiv.apply_symm_apply,inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h₂
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,h₂]

theorem pivot_shift (t : Time s) (u : V) :
    pivot A t (shift A M t u) = dual A M t (Hs.physical zero_le_one u) := by
  apply ContinuousLinearMap.ext
  intro φ
  have h := ContinuousLinearMap.adjoint_inner_left ((M t).pivotInverse (M t).plus)
    ((M t).plus.area u) ((M t).minus.area φ)
  rw [(M t).inverses clifford₁,(M t).pivot_eq,(M t).pivot_eq,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

end Curvature.Optical.Bootstrap.GraphPair
