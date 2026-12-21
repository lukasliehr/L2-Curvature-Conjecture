import Curvature.Sobolev.RealOperators

/-!
# Real-linear changes of the finite-dimensional value space

A real linear map is applied to real and imaginary parts separately
in the fixed orthonormal coordinates. This works even when the
chosen bases of the source and target are unrelated.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Complexified Hs Domain weight weight_pos axis)
open Sobolev.Complexified (realPart embed ofPair)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace Components
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def lift (A : E →L[ℝ] F) : Complexified E →L[ℝ] Complexified F :=
  let L := embed.toContinuousLinearMap.comp (A.comp (realPart E))
  L + Complex.I • (L.comp ((-Complex.I) • ContinuousLinearMap.id ℝ _))

theorem lift_apply (A : E →L[ℝ] F) (z : Complexified E) :
    lift A z = ofPair (A (realPart E z)) (A (realPart E (-Complex.I • z))) := rfl

theorem lift_pair (A : E →L[ℝ] F) (u v : E) :
    lift A (ofPair u v) = ofPair (A u) (A v) := by
  rw [lift_apply,Complexified.realPart_ofPair,neg_smul,Complexified.I_smul_ofPair,
    map_neg,Complexified.realPart_ofPair,neg_neg]

theorem lift_embed (A : E →L[ℝ] F) (u : E) :
    lift A (embed u) = embed (A u) := by
  simpa only [Complexified.ofPair,map_zero,smul_zero,add_zero] using lift_pair A u 0

theorem lift_conj (A : E →L[ℝ] F) (z : Complexified E) :
    lift A (Complexified.conjugate E z) = Complexified.conjugate F (lift A z) := by
  rw [← Complexified.ofPair_decomposition z,Complexified.conjugate_ofPair,lift_pair,lift_pair,
    Complexified.conjugate_ofPair,map_neg]

theorem lift_I (A : E →L[ℝ] F) (z : Complexified E) :
    lift A (Complex.I • z) = Complex.I • lift A z := by
  rw [← Complexified.ofPair_decomposition z,Complexified.I_smul_ofPair,lift_pair,lift_pair,
    Complexified.I_smul_ofPair,map_neg]

theorem lift_smul (A : E →L[ℝ] F) (z : Complexified E) (c : ℂ) :
    lift A (c • z) = c • lift A z := by
  have he : c • z = c.re • z + c.im • (Complex.I • z) := by
    rw [← Complex.coe_smul,← Complex.coe_smul,← mul_smul,← add_smul,Complex.re_add_im]
  rw [he,map_add,map_smul,map_smul,lift_I,← Complex.coe_smul,← Complex.coe_smul,
    ← mul_smul,← add_smul,Complex.re_add_im]

theorem lift_bound (A : E →L[ℝ] F) (z : Complexified E) :
    ‖lift A z‖ ≤ ‖A‖ * ‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Complexified.ofPair_decomposition z,lift_pair,mul_pow,Complexified.norm_ofPair_sq,
    Complexified.norm_ofPair_sq,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _)

end Components
end Curvature.Parabolic
