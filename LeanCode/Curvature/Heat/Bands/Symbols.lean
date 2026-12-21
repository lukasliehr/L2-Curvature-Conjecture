import Curvature.Heat.Bands.Support
import Curvature.Heat.Setting.Symbols.Extension

/-!
# Band and companion symbols in the bounded calculus

All finite sums, including those with gaps, are between zero
and one. The error after multiplication by the resolvent has
the same bound for any finite superset of an initial segment.
-/

open Filter Set
open scoped Topology Real
noncomputable section

namespace Curvature.Heat.Bands.Cutoff

variable (C : Cutoff) {a : ℝ} {j k : ℕ}

theorem ψ_eventually (j : ℕ) : ∀ᶠ a in atTop, C.ψ j a = 0 :=
  (eventually_ge_atTop ((4:ℝ)^(j+1))).mono fun _ ha =>
    by_contra fun h => (C.ψ_upper h).not_ge ha

theorem companion_eventually (j : ℕ) : ∀ᶠ a in atTop, C.companion j a = 0 :=
  (eventually_ge_atTop ((4:ℝ)^(j+2))).mono fun _ ha =>
    by_contra fun h => (C.companion_upper h).not_ge ha

def band (j : ℕ) : Symbol :=
  Symbol.cutoff (C.ψ j) (C.ψ_continuous j).continuousOn (C.ψ_eventually j)

def wide (j : ℕ) : Symbol :=
  Symbol.cutoff (C.companion j) (C.companion_continuous j).continuousOn (C.companion_eventually j)

def pass (j : ℕ) : Symbol :=
  Symbol.cutoff (C.low j) (C.low_continuous j).continuousOn
    ((eventually_ge_atTop ((4:ℝ)^(j+1))).mono fun _ ha => C.low_zero ha)

theorem band_val (j : ℕ) (ha : 0 ≤ a) : Symbol.val (C.band j) a = C.ψ j a :=
  Symbol.cutoff_val _ _ _ ha

theorem wide_val (j : ℕ) (ha : 0 ≤ a) : Symbol.val (C.wide j) a = C.companion j a :=
  Symbol.cutoff_val _ _ _ ha

theorem pass_val (j : ℕ) (ha : 0 ≤ a) : Symbol.val (C.pass j) a = C.low j a :=
  Symbol.cutoff_val _ _ _ ha

theorem band_range (j : ℕ) : C.band j ∈ Icc (0:Symbol) 1 :=
  ⟨Symbol.val_nonneg.mpr fun a ha => (C.ψ_range j a).1.trans_eq (C.band_val j ha).symm,
    Symbol.le_iff.mpr fun a ha => (C.band_val j ha).trans_le (C.ψ_range j a).2⟩

theorem wide_range (j : ℕ) : C.wide j ∈ Icc (0:Symbol) 1 :=
  ⟨Symbol.val_nonneg.mpr fun a ha => (C.companion_range j a).1.trans_eq (C.wide_val j ha).symm,
    Symbol.le_iff.mpr fun a ha => (C.wide_val j ha).trans_le (C.companion_range j a).2⟩

theorem pass_range (j : ℕ) : C.pass j ∈ Icc (0:Symbol) 1 :=
  ⟨Symbol.val_nonneg.mpr fun a ha => (C.low_range j a).1.trans_eq (C.pass_val j ha).symm,
    Symbol.le_iff.mpr fun a ha => (C.pass_val j ha).trans_le (C.low_range j a).2⟩

@[simp] theorem wide_band (j : ℕ) : C.wide j * C.band j = C.band j := by
  refine Symbol.ext fun a ha => ?_
  rw [Symbol.val_mul,C.wide_val j ha,C.band_val j ha]
  by_cases h : C.ψ j a = 0
  · rw [h,mul_zero]
  rw [C.companion_one (C.ψ_mem j ha h),one_mul]

theorem band_band (h : j+2 ≤ k ∨ k+2 ≤ j) : C.band k * C.band j = 0 := by
  refine Symbol.ext fun a ha => ?_
  rw [Symbol.val_mul,C.band_val k ha,C.band_val j ha,Symbol.val_zero]
  by_contra! hh
  have hj : C.ψ j a ≠ 0 := right_ne_zero_of_mul hh
  have hk : C.ψ k a ≠ 0 := left_ne_zero_of_mul hh
  rcases h with h|h
  · have := C.adjacent (by omega : j < k) hj hk
    omega
  · have := C.adjacent (by omega : k < j) hk hj
    omega

theorem sum_band (J : ℕ) : ∑ j ∈ Finset.range (J+1), C.band j = C.pass J := by
  refine Symbol.ext fun a ha => ?_
  simp only [Symbol.val_sum,C.band_val _ ha,C.pass_val _ ha,C.telescope]

theorem sum_le (s : Finset ℕ) : ∑ j ∈ s, C.band j ≤ 1 := by
  let J := s.sup id
  have hs : s ⊆ Finset.range (J+1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => (C.band_range j).1)).trans
    ((C.sum_band J).trans_le (C.pass_range J).2)

theorem residual (s : Finset ℕ) : (1:Symbol) - ∑ j ∈ s, C.band j ∈ Icc (0:Symbol) 1 :=
  ⟨sub_nonneg.mpr (C.sum_le s),sub_le_self _ (Finset.sum_nonneg fun j _ => (C.band_range j).1)⟩

theorem norm_residual (s : Finset ℕ) : ‖(1:Symbol) - ∑ j ∈ s, C.band j‖ ≤ 1 := by
  apply (Symbol.norm_le zero_le_one).mpr
  intro a ha
  rw [abs_of_nonneg (Symbol.val_nonneg.mp (C.residual s).1 _ ha)]
  exact Symbol.le_iff.mp (C.residual s).2 _ ha

theorem resolvent_error {s : Finset ℕ} {J : ℕ} (hs : Finset.range (J+1) ⊆ s) :
    ‖((1:Symbol) - ∑ j ∈ s, C.band j) * coord‖ ≤ (1+(4:ℝ)^J)⁻¹ := by
  apply (Symbol.norm_le (by positivity)).mpr
  intro a ha
  have h₀ := Symbol.val_nonneg.mp (C.residual s).1 a ha
  have h₁ := Symbol.le_iff.mp (C.residual s).2 a ha
  rw [Symbol.val_mul,Symbol.coord_val ha,abs_of_nonneg (mul_nonneg h₀ (by positivity))]
  rcases le_total a (4^J) with h|h
  · have hl : C.pass J ≤ ∑ j ∈ s, C.band j := by
      rw [← C.sum_band J]
      exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => (C.band_range j).1)
    have h' := Symbol.le_iff.mp hl a ha
    rw [C.pass_val J ha,C.low_one h] at h'
    rw [Symbol.val_sub,Symbol.val_one]
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (by positivity)).trans (by positivity)
  exact (mul_le_of_le_one_left (by positivity) h₁).trans
    (inv_anti₀ (by positivity) (add_le_add le_rfl h))

section Operators

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H] [Algebra ℝ (H →L[𝕜] H)]
    (op : Symbol →ₐ[ℝ] (H →L[𝕜] H))

def project (j : ℕ) := op (C.band j)
def enlarge (j : ℕ) := op (C.wide j)
def partialSum (J : ℕ) := ∑ j ∈ Finset.range (J+1), C.project op j

theorem partialSum_eq (J : ℕ) : C.partialSum op J = op (C.pass J) := by
  rw [← C.sum_band J,map_sum]
  rfl

theorem enlarge_project (j : ℕ) : C.enlarge op j * C.project op j = C.project op j := by
  rw [enlarge,project,← map_mul,C.wide_band]

theorem separated (h : j+2 ≤ k ∨ k+2 ≤ j) : C.project op k * C.project op j = 0 := by
  rw [project,project,← map_mul,C.band_band h,map_zero]

end Operators
end Curvature.Heat.Bands.Cutoff
