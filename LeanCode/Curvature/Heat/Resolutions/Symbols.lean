import Curvature.Heat.ProfileOperators
import Curvature.Heat.Bands.Resolution

/-!
# Inhomogeneous heat symbols

Definition 22.24 (`st:heat-b:resolutions`). Index zero is a genuine
low block with scale four. The subsequent indices use the band with
heat index one less than the resolution index.
-/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace Curvature.Heat.Profiles

open Profile (symbol band low high mass)

variable (p : Profiles) {a : ℝ} {j : ℕ}

def h : ℕ → Symbol
  | 0 => symbol p.n (-1)
  | j+1 => symbol (band p.n) j

theorem h_zero : p.h 0 = symbol p.n (-1) := rfl
theorem h_succ (j : ℕ) : p.h (j+1) = symbol (band p.n) j := rfl

theorem h_zero_val (ha : 0 ≤ a) : Symbol.val (p.h 0) a = low p.n (4*a) := by
  rw [h_zero,Profile.low_val p.moments _ ha,neg_neg,zpow_one]

theorem h_succ_val (j : ℕ) (ha : 0 ≤ a) :
    Symbol.val (p.h (j+1)) a = high p.n (4^(-(j:ℤ))*a) :=
  Profile.high_val p.moments j ha

theorem h_val (hj : 0 < j) (ha : 0 ≤ a) :
    Symbol.val (p.h j) a = high p.n (4^(1-(j:ℤ))*a) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [h_succ_val p i ha, Nat.cast_succ, show 1 - ((i:ℤ)+1) = -i by omega]

theorem h_limit (j : ℕ) : Symbol.limit (p.h j) = 0 := by
  cases j with
  | zero => exact Profile.symbol_limit p.moments.profile (-1)
  | succ j => exact Profile.symbol_limit (Profile.band_profile p.moments) j

theorem h_difference (j : ℕ) :
    p.h (j+1) = symbol p.n j - symbol p.n ((j:ℤ)-1) :=
  Profile.band_symbol p.moments j

theorem sum_h (J : ℕ) :
    ∑ j ∈ Finset.range (J+1), p.h j = symbol p.n ((J:ℤ)-1) := by
  induction J with
  | zero => simp [h_zero]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, h_difference, Nat.cast_succ, add_sub_cancel_right]
    abel

theorem sum_val (J : ℕ) (ha : 0 ≤ a) :
    (∑ j ∈ Finset.range (J+1), Symbol.val (p.h j) a) = low p.n (4^(1-(J:ℤ))*a) := by
  rw [← Symbol.val_sum, sum_h, Profile.low_val p.moments _ ha, neg_sub]

section Operators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Algebra ℝ (E →L[𝕜] E)] (op : Symbol →ₐ[ℝ] (E →L[𝕜] E))

def H (j : ℕ) := op (p.h j)

theorem sum_H (J : ℕ) :
    ∑ j ∈ Finset.range (J+1), p.H op j = op (symbol p.n ((J:ℤ)-1)) := by
  rw [← p.sum_h J, map_sum]
  rfl

end Operators

attribute [local instance] InnerProductSpace.complexToReal

open Initial.TensorBlocks (integralOp)

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (F : ClosedForm E V)

/-- Identification with the profile integrals in the complex Hilbert space. -/
theorem complex_blocks (J : ℕ) :
    p.H F.op 0 = integralOp F p.n (-1) ∧
    p.H F.op (J+1) = integralOp F (band p.n) J ∧
    ∑ j ∈ Finset.range (J+1), p.H F.op j = integralOp F p.n ((J:ℤ)-1) :=
  ⟨(F.profile_eq p.moments.profile _).symm,
    (F.profile_eq (Profile.band_profile p.moments) _).symm,
    (p.sum_H F.op J).trans (F.profile_eq p.moments.profile _).symm⟩

/-- The same formulas on the fixed real space with the same profile. -/
theorem real_blocks {F : ClosedForm E V} (A : F.Conjugation) (J : ℕ) :
    p.H A.op 0 = A.flow.Q p.n (-1) ∧
    p.H A.op (J+1) = A.flow.P p.n J ∧
    ∑ j ∈ Finset.range (J+1), p.H A.op j = A.flow.Q p.n ((J:ℤ)-1) :=
  ⟨(A.low_high p.moments (-1)).1.symm,(A.low_high p.moments J).2.symm,
    (p.sum_H A.op J).trans (A.low_high p.moments _).1.symm⟩

end Curvature.Heat.Profiles
