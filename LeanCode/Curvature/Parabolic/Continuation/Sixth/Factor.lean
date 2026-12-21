import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Integrating the sixth-order differential estimate

The exponential factor is nonincreasing after multiplication by
one plus the squared norm. This proof of `sc:paracont:continuation`
uses a derivative only on the interior of a closed prefix.
-/

open Filter Set
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Continuation.Sixth

theorem factor {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {a b B : ℝ} (hab : a ≤ b) {u : ℝ → Y}
    (hu : ContinuousOn u (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt u v t ∧
      2 * ⟪u t,v⟫ ≤ B * (1 + ‖u t‖^2)) :
    1 + ‖u b‖^2 ≤ Real.exp (B*(b-a)) * (1 + ‖u a‖^2) := by
  let z (t : ℝ) := Real.exp (-B*(t-a)) * (1 + ‖u t‖^2)
  have hc : ContinuousOn z (Icc a b) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).rexp.continuousOn.mul
      (continuousOn_const.add (hu.norm.pow 2))
  have hd {t : ℝ} (ht : t ∈ interior (Icc a b)) :
      ∃ d : ℝ, HasDerivAt z d t ∧ d ≤ 0 := by
    rw [interior_Icc] at ht
    obtain ⟨v,hv,he⟩ := h t ht
    refine ⟨_,((((hasDerivAt_id' t).sub_const a).const_mul (-B)).exp).mul
      (hv.norm_sq.const_add 1),?_⟩
    convert! mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-B*(t-a))).le
      (sub_nonpos.mpr he) using 1
    ring
  have ha : AntitoneOn z (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc ?_ ?_
    · intro t ht
      obtain ⟨d,hz,_⟩ := hd ht
      exact hz.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d,hz,hn⟩ := hd ht
      rw [hz.deriv]
      exact hn
  have hl := ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold z at hl
  rwa [sub_self,mul_zero,Real.exp_zero,one_mul,neg_mul,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] at hl

end Curvature.Parabolic.Continuation.Sixth
