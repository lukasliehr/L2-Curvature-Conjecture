import Curvature.Wave.Projection.Frequency

/-!
# Sharp Sobolev estimates for frequency projection

The norm and the inner product use the stored weighted Fourier class.
All order changes in the estimates are the canonical inclusions.

See `st:wave:projection`.
-/

open Filter MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Wave
open Sobolev

variable {d q : ℕ} {s r : ℝ}

/-- Canonical real order inclusion, preserving the unweighted Fourier class. -/
def lower (h : r ≤ s) : H d q s →L[ℝ] H d q r :=
  (((Hs.lower (d := d) (E := Complexified (Eucl q)) h).restrictScalars ℝ).comp
    (Hs.realSpace s d (Eucl q)).subtypeL).codRestrict _
    (fun u => Hs.lower_mem_realSpace h u.property)

theorem lower_frequency (h : r ≤ s) (u : H d q s) :
    (lower h u).val.frequency =ᵐ[volume] u.val.frequency := Hs.frequency_lower h _

theorem lower_bound (h : r ≤ s) (u : H d q s) :
    ‖lower h u‖ ≤ ‖u‖ := Hs.norm_lower_le h u.val

theorem project_frequency (N : ℕ) (u : H d q s) :
    (project N s u).val.frequency =ᵐ[volume] Projection.cutoff N u :=
  Projection.cut_ae N (le_add_of_nonneg_right zero_le_one) u

theorem project_stored (N : ℕ) (u : H d q s) :
    (project N s u).val.stored =ᵐ[volume]
      (fun ξ => if weight ξ ≤ N then u.val.stored ξ else 0) := by
  filter_upwards [project_frequency N u] with ξ hξ
  rw [← (project N s u).val.recover, hξ]
  by_cases hx : weight ξ ≤ N <;> simp [Projection.cutoff, hx, Hs.recover]

theorem project_norm (N : ℕ) (u : H d q s) : ‖project N s u‖ ≤ ‖u‖ := by
  change ‖(project N s u).val.stored‖ ≤ ‖u.val.stored‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [project_stored N u] with ξ hξ
  rw [hξ]
  split <;> simp

theorem projectGain_norm (N : ℕ) (u : H d q s) :
    ‖projectGain N s u‖ ≤ (N : ℝ) * ‖u‖ := Projection.cut_bound N le_rfl u

theorem lower_projectGain (N : ℕ) (u : H d q s) :
    lower (le_add_of_nonneg_right zero_le_one) (projectGain N s u) = project N s u := by
  apply Subtype.ext
  apply Hs.frequency_ext
  exact (lower_frequency _ _).trans ((Projection.cut_ae N le_rfl u).trans
    (project_frequency N u).symm)

theorem lower_project (N : ℕ) (h : r ≤ s) (u : H d q s) :
    lower h (project N s u) = project N r (lower h u) := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine ((lower_frequency _ _).trans (project_frequency N u)).trans
    (EventuallyEq.trans ?_ (project_frequency N (lower h u)).symm)
  filter_upwards [lower_frequency h u] with ξ hξ
  rw [Projection.cutoff, Projection.cutoff, hξ]

@[simp] theorem project_idem (N : ℕ) (u : H d q s) :
    project N s (project N s u) = project N s u := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine (project_frequency N _).trans ?_
  filter_upwards [project_frequency N u] with ξ hξ
  rw [Projection.cutoff, hξ, Projection.cutoff]
  split <;> simp

/-- The order s tail of a class at s+1 has the exact reciprocal cutoff bound. -/
theorem project_tail {N : ℕ} (hN : 1 ≤ N) (u : H d q (s+1)) :
    let v := lower (r := s) (le_add_of_nonneg_right zero_le_one) u
    ‖v - project N s v‖ ≤ (N : ℝ)⁻¹ * ‖u‖ := by
  intro v
  change ‖v.val.stored - (project N s v).val.stored‖ ≤ (N : ℝ)⁻¹ * ‖u.val.stored‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have he : v.val.stored =ᵐ[volume] (fun ξ => weight ξ ^ (s-(s+1)) • u.val.stored ξ) :=
    Hs.lower_stored (le_add_of_nonneg_right zero_le_one) u.val
  filter_upwards [he, project_stored N v, Lp.coeFn_sub v.val.stored (project N s v).val.stored]
    with ξ hv hp hsub
  rw [hsub, Pi.sub_apply, hp]
  by_cases hx : weight ξ ≤ N
  · rw [if_pos hx, sub_self, norm_zero]
    positivity
  · rw [if_neg hx, sub_zero, hv, show s-(s+1) = -1 by ring, Real.rpow_neg_one, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos ξ).le)]
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
    exact mul_le_mul_of_nonneg_right (by
      simpa only [one_div] using one_div_le_one_div_of_le hn (not_le.mp hx).le) (norm_nonneg _)

/-- The real pairing is the real part of the integral pairing in stored coordinates. -/
theorem project_symmetric (N : ℕ) (u v : H d q s) :
    ⟪project N s u, v⟫ = ⟪u, project N s v⟫ := by
  change ⟪(project N s u).val, v.val⟫ = ⟪u.val, (project N s v).val⟫
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  apply congrArg
  change inner ℂ (project N s u).val.stored v.val.stored =
    inner ℂ u.val.stored (project N s v).val.stored
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [project_stored N u,project_stored N v] with ξ hu hv
  rw [hu,hv]
  split <;> simp

end Curvature.Wave
