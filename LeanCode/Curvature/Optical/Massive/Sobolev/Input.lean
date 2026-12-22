import Curvature.Optical.Massive.Sobolev.Pivot

/-!
# The two list maps at order zero

Restricted fields are included and read. Given any list we reverse
the density change and apply the orthogonal projection. Their
composition on the physical pivot is pointwise P in frame components.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Projection
open Sharp (X)
open Sharp.Frame (Leaf)

variable {ι : Type*} [Fintype ι] {K : ℝ} {p q : ι → ℕ} {L : Leaf K} (R : Projection L p q)

def forward : R.Pivot →L[ℝ] Physical p q :=
  (read L p q).toContinuousLinearMap.comp R.Pivot.subtypeL

def back : Physical p q →L[ℝ] R.Pivot :=
  R.restrictPivot.comp (read L p q).symm.toContinuousLinearMap

theorem forward_apply (x : R.Pivot) : R.forward x = read L p q x.val := rfl
theorem back_apply (y : Physical p q) :
    R.back y = R.restrictPivot ((read L p q).symm y) := rfl

theorem back_forward (x : R.Pivot) : R.back (R.forward x) = x := by
  rw [R.back_apply,R.forward_apply,ContinuousLinearEquiv.symm_apply_apply,R.restrictPivot_subtype]

theorem forward_injective : Function.Injective R.forward :=
  (show Function.LeftInverse R.back R.forward from R.back_forward).injective

theorem forward_ae (x : R.Pivot) : ⇑(R.forward x) =ᵐ[volume] x.val := read_ae L x.val

theorem forward_back (y : Physical p q) :
    ⇑(R.forward (R.back y)) =ᵐ[volume] fun x => R.P x (y x) := by
  refine (R.forward_ae _).trans (L.P.ae_iff.mp ?_)
  refine (R.onPivot_ae ((read L p q).symm y)).trans ?_
  exact (unread_ae L y).mono fun x he => congrArg (R.P x) he

theorem forward_fixed (x : R.Pivot) : ∀ᵐ z ∂volume, R.P z (R.forward x z) = R.forward x z := by
  have he := R.forward_back (R.forward x)
  rw [R.back_forward] at he
  exact he.symm

theorem fixed_iff (y : Physical p q) :
    y ∈ Set.range R.forward ↔ ∀ᵐ x ∂volume, R.P x (y x) = y x := by
  constructor
  · rintro ⟨x,rfl⟩
    exact R.forward_fixed x
  · intro h
    exact ⟨R.back y,Lp.ext ((R.forward_back y).trans h)⟩

theorem forward_bound (x : R.Pivot) : ‖R.forward x‖ ≤ endpoint K p q * ‖x‖ :=
  (read_bound L x.val).trans (mul_le_mul_of_nonneg_right endpoint_sqrt (norm_nonneg _))

theorem back_bound (y : Physical p q) : ‖R.back y‖ ≤ endpoint K p q * ‖y‖ :=
  ((R.restrictPivot_bound _).trans (unread_bound L y)).trans
    (mul_le_mul_of_nonneg_right endpoint_sqrt (norm_nonneg _))

end Curvature.Optical.Massive.Projection
