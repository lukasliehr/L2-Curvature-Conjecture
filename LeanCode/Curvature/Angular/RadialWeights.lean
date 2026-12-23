import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The sign and the two radial weights

Lemma `st:angular:sign`. For unit vectors `z,w` the projections of `w` and `z` to the opposite
tangent planes pair with tangent vectors like `-(z-w)` and `z-w`, and `z·w-1 = -|z-w|²/2`. This
gives the sign and the powers of the radii in the kernel. The statements hold in every real inner
product space.
-/

open scoped RealInnerProductSpace

namespace Curvature.Angular.RadialWeights

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {z w P P' : V}

/-- The two projections and the chord identity. -/
theorem projections (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hP : ⟪P,z⟫ = 0) (hP' : ⟪P',w⟫ = 0) :
    ⟪w - ⟪z,w⟫ • z,P⟫ = -⟪z - w,P⟫ ∧ ⟪z - ⟪z,w⟫ • w,P'⟫ = ⟪z - w,P'⟫ ∧
      ⟪z,w⟫ - 1 = -‖z - w‖ ^ 2 / 2 := by
  have h₁ : ⟪z,P⟫ = 0 := (real_inner_comm _ _).trans hP
  have h₂ : ⟪w,P'⟫ = 0 := (real_inner_comm _ _).trans hP'
  refine ⟨?_,?_,?_⟩
  · simp only [inner_sub_left,real_inner_smul_left,h₁]
    ring
  · simp only [inner_sub_left,real_inner_smul_left,h₂]
    ring
  · rw [norm_sub_sq_real,hz,hw]
    ring

/-- The signed product of the projections with the two radial weights. -/
theorem weights (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hP : ⟪P,z⟫ = 0) (hP' : ⟪P',w⟫ = 0) (h : z ≠ w)
    {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') :
    l ^ 2 * l' ^ 2 / (l * l' * (⟪z,w⟫ - 1) ^ 2) *
        (⟪w - ⟪z,w⟫ • z,P⟫ * ⟪z - ⟪z,w⟫ • w,P'⟫) =
      -4 * l * l' * (⟪z - w,P⟫ * ⟪z - w,P'⟫ / ‖z - w‖ ^ 4) := by
  obtain ⟨h₁,h₂,h₃⟩ := projections hz hw hP hP'
  have hd : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [h₁,h₂,h₃]
  field_simp
  ring

end Curvature.Angular.RadialWeights
