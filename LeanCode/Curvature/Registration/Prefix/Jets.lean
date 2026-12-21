import Curvature.Registration.Prefix.Jets.Basic
import Curvature.Registration.Prefix.Budgets

/-!
# Optional estimates instantiated on the registered window

Items (4)–(6) of `jet:setting` for the terminal bounds witness.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Jets

open Extension.Classical (Choices Setup)
universe u v w z a b r
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : NormalizedInput.{a,b} s cStar Cext M η}
    {ι : Type*}

namespace Setting

variable {P : Family.Registered W F A.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Setting A P j ηE ME) (i : ι)

include h in
theorem estimates (B : Terminal.Bounds.{a,b,z,z,v,w} A) :
    Majorants j (P.I i).Dq (F.C'*η) (B.L j) ∧
      Coefficients (P.I i) j (P.I i).Dq M (coefficientCost F B.C j) ∧
      Nonempty (Atoms.{u,v,w,z,a,b,0} (P.I i) j (P.I i).Dq (orderCost B.C j)) :=
  (P.I i).budgets B h.positive h.small

end Setting
end Curvature.Registration.Prefix.Jets
