import Curvature.Registration.Prefix.Jets.Basic
import Curvature.Registration.Family.WindowEnergy
import Curvature.Analysis.Sequence

/-!
# The unweighted zeroth-order flux

For `jet:flux`, slot zero at order zero is exactly the first
curvature slot. The factor two from removing the lapse stays
inside the square root.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)

theorem Family.Base.Gq_zero {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ}
    {F : FamilyConstants} {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Family.Base W F A) : I.Gq 0 = I.fullFlux := rfl

namespace Prefix.Jets.Setting

open Extension.Classical (Choices Setup)
universe u v w z a b
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : NormalizedInput.{a,b} s cStar Cext M η}
    {ι : Type*} {P : Family.Registered W F A.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Setting A P j ηE ME)

include h

theorem first_flux :
    Sequence.ellTwo (fun i => (P.I i).Gq 0) ≤
      ENNReal.ofReal (√(2*F.CE*F.N)) * W.jetSize 0 W.a := by
  apply Regional.le_of_square
  have hp := F.CE_pos
  rw [Sequence.ellTwo,← ENNReal.rpow_two,one_div,ENNReal.rpow_inv_rpow two_ne_zero,
    W.jetSize_zero,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity),ENNReal.ofReal_mul (by positivity : 0 ≤ 2*F.CE),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast,
    mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt W.scale.le,← mul_assoc]
  simp only [Family.Base.Gq_zero]
  exact (P.window_energy h.small h.bulk).1

theorem zero_finite (i : ι) : (P.I i).Gq 0 < ⊤ := by
  rw [Family.Base.Gq_zero]
  exact ((P.I i).member_finite h.small h.bulk).1

end Prefix.Jets.Setting
end Curvature.Registration
