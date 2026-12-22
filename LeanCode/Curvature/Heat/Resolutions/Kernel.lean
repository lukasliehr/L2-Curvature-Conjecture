import Curvature.Heat.Resolutions.Symbols

/-!
# Finite sums with gaps for a signed heat profile

For `st:heat-b:resolutions`, the positivity is that of the exponential
increments inside the integral. The resulting symbols can have either
sign. The error on the range of the resolvent is controlled uniformly
over every finite superset of an initial segment.
-/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace Curvature.Heat.Profiles

open Profile (symbol mass)

variable {a s : ℝ} {J : ℕ} {E : Finset ℕ}

def lowKernel (J : ℕ) (a s : ℝ) : ℝ := Real.exp (-(s*(4^(1-(J:ℤ))*a)))

def piece : ℕ → ℝ → ℝ → ℝ
  | 0 => lowKernel 0
  | j+1 => fun a s => lowKernel (j+1) a s - lowKernel j a s

theorem piece_nonneg (ha : 0 ≤ a) (hs : 0 ≤ s) (j : ℕ) : 0 ≤ piece j a s := by
  cases j with
  | zero => exact (Real.exp_pos _).le
  | succ j =>
    rw [piece,sub_nonneg,lowKernel,lowKernel,Real.exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega)) ha) hs

theorem piece_telescope (J : ℕ) (a s : ℝ) :
    ∑ j ∈ Finset.range (J+1), piece j a s = lowKernel J a s := by
  induction J with
  | zero => simp [piece]
  | succ J ih => rw [Finset.sum_range_succ,ih,piece,add_sub_cancel]

theorem piece_sum_le (ha : 0 ≤ a) (hs : 0 ≤ s) (E : Finset ℕ) :
    (∑ j ∈ E, piece j a s) ≤ 1 := by
  let J := E.sup id
  have he : E ⊆ Finset.range (J+1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  refine (Finset.sum_le_sum_of_subset_of_nonneg he (fun j _ _ => piece_nonneg ha hs j)).trans ?_
  rw [piece_telescope,lowKernel,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

theorem piece_sum_lower (ha : 0 ≤ a) (hs : 0 ≤ s) (he : Finset.range (J+1) ⊆ E) :
    lowKernel J a s ≤ ∑ j ∈ E, piece j a s := by
  rw [← piece_telescope]
  exact Finset.sum_le_sum_of_subset_of_nonneg he fun j _ _ => piece_nonneg ha hs j

variable (p : Profiles)

theorem low_integral (J : ℕ) (ha : 0 ≤ a) :
    IntegrableOn (fun s => p.n s * lowKernel J a s) Time ∧
    Symbol.val (symbol p.n ((J:ℤ)-1)) a = ∫ s in Time, p.n s * lowKernel J a s := by
  refine ⟨p.moments.profile.transform_integrable (show 0 ≤ (4:ℝ)^(1-(J:ℤ))*a by positivity),?_⟩
  rw [Profile.symbol_val p.moments.profile _ ha,neg_sub]
  rfl

theorem piece_integral (j : ℕ) (ha : 0 ≤ a) :
    IntegrableOn (fun s => p.n s * piece j a s) Time ∧
    Symbol.val (p.h j) a = ∫ s in Time, p.n s * piece j a s := by
  cases j with
  | zero => simpa only [piece,h_zero,Nat.cast_zero,zero_sub] using p.low_integral 0 ha
  | succ j =>
    obtain ⟨h₁,e₁⟩ := p.low_integral (j+1) ha
    obtain ⟨h₀,e₀⟩ := p.low_integral j ha
    simp only [piece,mul_sub]
    refine ⟨h₁.sub h₀,?_⟩
    rw [integral_sub h₁ h₀,← e₁,← e₀,h_difference,Symbol.val_sub,Nat.cast_succ,add_sub_cancel_right]

theorem sum_integral (E : Finset ℕ) (ha : 0 ≤ a) :
    Symbol.val (∑ j ∈ E, p.h j) a = ∫ s in Time, p.n s * (∑ j ∈ E, piece j a s) := by
  simp only [Symbol.val_sum,fun j => (p.piece_integral j ha).2,Finset.mul_sum]
  exact (integral_finsetSum _ (fun j _ => (p.piece_integral j ha).1)).symm

theorem norm_sum (E : Finset ℕ) : ‖∑ j ∈ E, p.h j‖ ≤ mass p.n := by
  refine (Symbol.norm_le (Profile.mass_nonneg _)).mpr fun a ha => ?_
  rw [p.sum_integral E ha]
  refine (Profile.supported p.moments.profile _ (B := 1) ?_).trans_eq (mul_one _)
  intro s hs
  have hs₀ := zero_le_one.trans (p.moments.support hs).1.le
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => piece_nonneg ha hs₀ j)]
  exact piece_sum_le ha hs₀ E

theorem sum_error (ha : 0 ≤ a) (he : Finset.range (J+1) ⊆ E) :
    |1 - Symbol.val (∑ j ∈ E, p.h j) a| ≤ 2 * mass p.n * 4^(1-(J:ℤ)) * a := by
  have hi : IntegrableOn (fun s => p.n s * ∑ j ∈ E, piece j a s) Time := by
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun j _ => (p.piece_integral j ha).1
  have heq : 1 - Symbol.val (∑ j ∈ E, p.h j) a =
      ∫ s in Time, p.n s * (1 - ∑ j ∈ E, piece j a s) := by
    simp only [mul_sub,mul_one]
    rw [p.sum_integral E ha, integral_sub p.moments.profile.integrable hi, p.moments.total]
  rw [heq]
  refine (Profile.supported p.moments.profile _ (B := 2 * (4^(1-(J:ℤ)) * a)) ?_).trans_eq (by ring)
  intro s hs
  have hs₀ := zero_le_one.trans (p.moments.support hs).1.le
  rw [abs_of_nonneg (sub_nonneg.mpr (piece_sum_le ha hs₀ E))]
  refine (sub_le_sub_left (piece_sum_lower ha hs₀ he) _).trans ?_
  exact (Profile.one_sub_exp (show 0 ≤ s * (4^(1-(J:ℤ)) * a) by positivity)).2.trans
    (mul_le_mul_of_nonneg_right (p.moments.support hs).2.le (by positivity))

theorem resolvent_error (he : Finset.range (J+1) ⊆ E) :
    ‖((1:Symbol) - ∑ j ∈ E, p.h j) * coord‖ ≤ 2 * mass p.n * 4^(1-(J:ℤ)) := by
  have hp := Profile.mass_nonneg p.n
  refine (Symbol.norm_le (by positivity)).mpr fun a ha => ?_
  rw [Symbol.val_mul,Symbol.coord_val ha,Symbol.val_sub,Symbol.val_one,abs_mul,
    abs_of_pos (by positivity : 0 < (1+a)⁻¹),← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact (p.sum_error ha he).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (by positivity))

end Curvature.Heat.Profiles
