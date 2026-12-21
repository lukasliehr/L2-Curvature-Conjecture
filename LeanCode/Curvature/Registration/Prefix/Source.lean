import Curvature.Registration.Prefix.Source.Uniform
import Curvature.Registration.Prefix.Jets

/-!
# Covariant wave source with one physical factor

Lemma `jet:source`. The general six-item statements are
`Source.base` and `Source.step`. Here we insert the estimates
of the very same terminal witness on a registered window.
Only its order constants through j enter the coefficient.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Jets

open Extension.Classical (Choices Setup)
universe u v w z a b

def sourceFactor (F : FamilyConstants) (M ME L : ℝ) (C : ℕ → ℝ) (j : ℕ) :=
  ENNReal.ofReal (Source.constant.{u,v,w,z,a,b} F ME j L M
    (coefficientCost F C j) (orderCost C j))

theorem sourceFactor_lt_top (F : FamilyConstants) (M ME L : ℝ) (C : ℕ → ℝ) (j : ℕ) :
    sourceFactor.{u,v,w,z,a,b} F M ME L C j < ⊤ := ENNReal.ofReal_lt_top

theorem sourceFactor_ge (F : FamilyConstants) (M ME L : ℝ) (C : ℕ → ℝ) (j : ℕ) :
    1 ≤ sourceFactor.{u,v,w,z,a,b} F M ME L C j :=
  ENNReal.one_le_ofReal.mpr (Source.constant_ge ..)

namespace Setting

variable {cfg : Choices} {s : Setup cfg} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {N : NormalizedInput.{a,b} s cStar Cext M η}
    {ι : Type*} {P : Family.Registered W F N.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Setting N P j ηE ME)
    (B : Terminal.Bounds.{a,b,z,z,v,w} N) (i : ι)

include h

theorem source_base :
    let I := P.I i
    I.boxNorm 0 ≤ sourceFactor.{u,v,w,z,a,b} F M ME (B.L j) B.C j *
      (I.budget 1 * I.Gq 0 + ENNReal.ofReal (F.C'*η) * I.Y 1) := by
  intro I
  obtain ⟨hD,hc,⟨ha⟩⟩ := h.estimates i B
  have he := Source.base h i hD hc ha
  dsimp only at he
  rwa [(P.I i).ofReal_Dq B] at he

theorem source_step {p : ℕ} (hp : 2 ≤ p) (hj : p ≤ j) :
    let I := P.I i
    I.boxNorm (p-1) ≤ sourceFactor.{u,v,w,z,a,b} F M ME (B.L j) B.C j *
      (∑ q ∈ Finset.range (p-1), (I.budget ((p-1-q)+1) * I.Gq q +
        I.budget (p-1-q) * I.Y (q+1))) := by
  intro I
  obtain ⟨hD,hc,⟨ha⟩⟩ := h.estimates i B
  have he := Source.step h i hD hc ha hp hj
  simp only [(P.I i).ofReal_Dq B] at he
  exact he

end Setting
end Curvature.Registration.Prefix.Jets
