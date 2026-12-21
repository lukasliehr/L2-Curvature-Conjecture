import Curvature.Heat.Bands.Cutoff
import Mathlib.Data.Set.Card

/-!
# Support and overlap for the spectral partition

Definition `st:heat-b:bands`. Supports are relative to the closed
half-line. Division by four or sixteen avoids truncated subtraction
of natural exponents. In particular the first positive companion
has lower endpoint one quarter.
-/

open Filter Set
open scoped ContDiff Topology Real
noncomputable section

namespace Curvature.Heat.Bands

def core (j : ℕ) := Icc (if j = 0 then 0 else (4:ℝ)^j/4) (4^(j+1))
def window (j : ℕ) := Icc (if j = 0 then 0 else (4:ℝ)^j/16) (4^(j+2))

@[simp] theorem core_zero : core 0 = Icc (0:ℝ) 4 := by norm_num [core]
@[simp] theorem window_zero : window 0 = Icc (0:ℝ) 16 := by norm_num [window]

theorem core_succ (j : ℕ) : core (j+1) = Icc ((4:ℝ)^j) (4^(j+2)) := by
  simp [core,pow_succ]

theorem window_succ (j : ℕ) : window (j+1) = Icc ((4:ℝ)^j/4) (4^(j+3)) := by
  simp only [window,Nat.succ_ne_zero,if_false]
  rw [pow_succ]
  congr 1
  ring

def support (f : ℝ → ℝ) := tsupport fun x : Ici (0:ℝ) => f x.val

theorem mem_support {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : f a ≠ 0) :
    (⟨a,ha⟩ : Ici (0:ℝ)) ∈ support f :=
  subset_tsupport _ h

theorem support_subset {f : ℝ → ℝ} {W : Set ℝ} (hw : IsClosed W)
    (h : ∀ a, 0 ≤ a → f a ≠ 0 → a ∈ W) :
    support f ⊆ Subtype.val ⁻¹' W :=
  closure_minimal (fun x hx => h _ x.property hx) (hw.preimage continuous_subtype_val)

namespace Cutoff
variable (C : Cutoff) {a : ℝ} {j k : ℕ}

theorem ψ_upper (h : C.ψ j a ≠ 0) : a < 4^(j+1) := by
  by_contra! hh
  apply h
  cases j with
  | zero => exact C.low_zero hh
  | succ j =>
    simp only [ψ]
    rw [C.low_zero hh,C.low_zero (le_trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_succ (j+1))) hh),sub_self]

theorem ψ_lower (h : C.ψ (j+1) a ≠ 0) : 4^j < a := by
  by_contra! hh
  apply h
  simp only [ψ]
  rw [C.low_one (hh.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_succ j))),
    C.low_one hh,sub_self]

theorem ψ_mem (j : ℕ) (ha : 0 ≤ a) (h : C.ψ j a ≠ 0) : a ∈ core j := by
  cases j with
  | zero => rw [core_zero]; exact ⟨ha,by simpa using (C.ψ_upper h).le⟩
  | succ j => rw [core_succ]; exact ⟨(C.ψ_lower h).le,(C.ψ_upper h).le⟩

theorem ψ_support (j : ℕ) : support (C.ψ j) ⊆ Subtype.val ⁻¹' core j :=
  support_subset isClosed_Icc (fun _ => C.ψ_mem j)

private theorem inner_one (h : a ≤ 4^j/4) : C.scaled (2^j/2) a = 1 := by
  apply C.scaled_one (by positivity)
  rwa [div_pow,pow_right_comm,show (2:ℝ)^2 = 4 by norm_num]

private theorem inner_zero (h : 4^j ≤ a) : C.scaled (2^j/2) a = 0 := by
  apply C.scaled_zero (by positivity)
  rw [div_pow,pow_right_comm,show (2:ℝ)^2 = 4 by norm_num]
  linarith

theorem companion_upper (h : C.companion j a ≠ 0) : a < 4^(j+2) := by
  by_contra! hh
  apply h
  cases j with
  | zero => exact C.low_zero hh
  | succ j =>
    simp only [companion]
    rw [C.low_zero hh,C.inner_zero (le_trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : j ≤ j+3)) hh),sub_self]

theorem companion_lower (h : C.companion (j+1) a ≠ 0) : 4^j/4 < a := by
  by_contra! hh
  have he : a ≤ 4^(j+2) := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : j ≤ j+2))
    linarith [show (0:ℝ) < 4^j by positivity]
  exact h (by simp only [companion]; rw [C.low_one he,C.inner_one hh,sub_self])

theorem companion_mem (j : ℕ) (ha : 0 ≤ a) (h : C.companion j a ≠ 0) : a ∈ window j := by
  cases j with
  | zero => rw [window_zero]; exact ⟨ha,by have := (C.companion_upper h).le; norm_num at this; exact this⟩
  | succ j => rw [window_succ]; exact ⟨(C.companion_lower h).le,(C.companion_upper h).le⟩

theorem companion_support (j : ℕ) : support (C.companion j) ⊆ Subtype.val ⁻¹' window j :=
  support_subset isClosed_Icc (fun _ => C.companion_mem j)

theorem companion_one (h : a ∈ core j) : C.companion j a = 1 := by
  cases j with
  | zero => rw [core_zero] at h; exact C.low_one (by simpa using h.2)
  | succ j =>
    rw [core_succ] at h
    simp only [companion]
    rw [C.low_one h.2,C.inner_zero h.1,sub_zero]

theorem companion_on_support (j : ℕ) {x : Ici (0:ℝ)} (hx : x ∈ support (C.ψ j)) :
    C.companion j x.val = 1 := C.companion_one (C.ψ_support j hx)

theorem adjacent (hjk : j < k) (hj : C.ψ j a ≠ 0) (hk : C.ψ k a ≠ 0) : k = j+1 := by
  cases k with
  | zero => omega
  | succ k =>
    have hh := (C.ψ_lower hk).trans (C.ψ_upper hj)
    have hlt : k < j+1 := lt_of_not_ge (fun hn => hh.not_ge
      (pow_le_pow_right₀ (by norm_num) hn))
    omega

theorem overlap (a : ℝ) : {j | C.ψ j a ≠ 0}.encard ≤ 2 := by
  classical
  by_cases h : ∃ j, C.ψ j a ≠ 0
  · let i := Nat.find h
    have hu : {j | C.ψ j a ≠ 0} ⊆ ({i,i+1} : Set ℕ) := by
      intro j hj
      rcases (show i ≤ j from Nat.find_min' h hj).eq_or_lt with he|hl
      · exact Or.inl he.symm
      exact Or.inr (C.adjacent hl (Nat.find_spec h) hj)
    exact (encard_mono hu).trans_eq (encard_pair (by omega))
  · push Not at h
    simp [h]

theorem ψ_compact (j : ℕ) :
    HasCompactSupport (fun x : Ici (0:ℝ) => C.ψ j x.val) :=
  (isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage
    (show IsCompact (core j) from isCompact_Icc)).of_isClosed_subset (isClosed_tsupport _)
    (C.ψ_support j)

theorem companion_compact (j : ℕ) :
    HasCompactSupport (fun x : Ici (0:ℝ) => C.companion j x.val) :=
  (isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage
    (show IsCompact (window j) from isCompact_Icc)).of_isClosed_subset (isClosed_tsupport _)
    (C.companion_support j)

end Cutoff
end Curvature.Heat.Bands
