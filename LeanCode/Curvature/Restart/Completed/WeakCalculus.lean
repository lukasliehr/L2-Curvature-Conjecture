import Curvature.Restart.Completed.Distributions
import Curvature.Restart.Completed.Operations

/-!
# Weak calculus in coordinates

Statement of `st:fm160-1:weak-calculus`. Distributional derivatives and the Leibniz rule are
in `Distributions`. Here the covector is complex and the lengths are written with the
Hermitian pairing. The bound for the derivative holds at every point of the open set for the
displayed representative, hence almost everywhere for any other weak derivative.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form)
open Sobolev

variable {d : ℕ} {O : Opens (Domain d)} {g : Domain d → Form (Domain d)}
    {U : Domain d → Domain d →L[ℝ] ℂ} {P : Domain d → Domain d →L[ℝ] Domain d →L[ℝ] ℂ} {δ : ℝ}

/-- The length of a complex covector comes from the Hermitian pairing. -/
theorem length_herm (B : Form (Domain d)) (Z : Domain d →L[ℝ] ℂ) :
    length B Z = √(herm B Z Z).re := by rw [re_herm]; rfl

/-- The regularized length of a complex `H¹_loc` covector: its range, its weak derivative and
the bound by the covariant derivative. -/
theorem regularized_length (hg : IsPositiveOn g O) (hU : LocalH1 O U P) (hδ : 0 < δ) :
    (∀ x ∈ O, 0 ≤ √(length (g x) (U x) ^ 2 + δ ^ 2) - δ ∧
      √(length (g x) (U x) ^ 2 + δ ^ 2) - δ ≤ length (g x) (U x)) ∧
    ∃ D : Domain d → Domain d →L[ℝ] ℝ,
      LocalH1 O (fun x => √(length (g x) (U x) ^ 2 + δ ^ 2) - δ) D ∧
      (∀ x ∈ O, ∀ v, D x v = (herm (g x) (covariant g U P x v) (U x)).re /
        √(length (g x) (U x) ^ 2 + δ ^ 2)) ∧
      ∀ x ∈ O, length (g x) (D x) ≤ length₂ (g x) (covariant g U P x) := by
  have he {x : Domain d} (hx : x ∈ O) :
      √(length (g x) (U x) ^ 2 + δ ^ 2) - δ = regular g δ U x := by
    rw [(hg.form hx).length_sq,regular]
  refine ⟨fun x hx => ?_,_,(regular_weak hg hU hδ).congr ?_ .rfl,fun x hx v => ?_,
    fun x hx => (hg.form hx).slope_le _ _ _⟩
  · rw [he hx]
    exact regular_range hδ.le (hg.form hx)
  · filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with x hx
    exact (he hx).symm
  · rw [slope_apply,re_herm,(hg.form hx).length_sq]

/-- The same derivative and bound for the length itself. The quotient is zero where the
covector vanishes. -/
theorem weak_length (hg : IsPositiveOn g O) (hU : LocalH1 O U P) :
    ∃ D : Domain d → Domain d →L[ℝ] ℝ,
      LocalH1 O (fun x => length (g x) (U x)) D ∧
      (∀ x ∈ O, ∀ v, D x v = (herm (g x) (covariant g U P x v) (U x)).re /
        length (g x) (U x)) ∧
      ∀ x ∈ O, length (g x) (D x) ≤ length₂ (g x) (covariant g U P x) := by
  refine ⟨_,length_weak hg hU,fun x hx v => ?_,fun x hx => (hg.form hx).slope_le _ _ _⟩
  rw [slope_apply,re_herm,zero_pow two_ne_zero,add_zero]
  rfl

/-- The bound holds almost everywhere for every weak derivative of the length. -/
theorem weak_length_bound (hg : IsPositiveOn g O) (hU : LocalH1 O U P)
    {D : Domain d → Domain d →L[ℝ] ℝ} (hD : LocalH1 O (fun x => length (g x) (U x)) D) :
    ∀ᵐ x ∂volume.restrict O, length (g x) (D x) ≤ length₂ (g x) (covariant g U P x) := by
  obtain ⟨D',h,-,hb⟩ := weak_length hg hU
  filter_upwards [hD.unique h,ae_restrict_mem O.isOpen.measurableSet] with x hx hx'
  rw [hx]
  exact hb x hx'

end Curvature.Restart.Completed
