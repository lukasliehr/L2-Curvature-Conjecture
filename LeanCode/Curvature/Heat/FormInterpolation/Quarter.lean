import Curvature.Heat.FormInterpolation.Fixed
import Curvature.Heat.Setting.Real

/-!
# The fourth root on the real fixed space

Injectivity on the complex space forces every preimage of a
fixed vector to be fixed. This identifies the restricted range.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Heat.ClosedForm

attribute [local instance] InnerProductSpace.complexToReal
open Interpolation
namespace Conjugation
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {F : ClosedForm H V} (A : Conjugation F)

def fixedQuarter := A.op quarterSymbol

@[simp] theorem fixedQuarter_apply (x : A.ambient.fixed) :
    (A.fixedQuarter x : H) = F.quarter x := rfl

theorem quarter_comm (x : H) :
    A.ambient.J (F.quarter x) = F.quarter (A.ambient.J x) :=
  A.calculus_comm quarterSymbol x

theorem fixedQuarter_injective : Function.Injective A.fixedQuarter := by
  intro x y he
  exact Subtype.ext (F.quarter_injective (congrArg Subtype.val he))

theorem fixedQuarter_range (x : A.ambient.fixed) :
    x ∈ A.fixedQuarter.range ↔ (x : H) ∈ F.quarter.range := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  · rintro ⟨y,hy⟩
    change F.quarter y = (x : H) at hy
    have hm : y ∈ A.ambient.fixed := by
      rw [A.ambient.mem_fixed]
      apply F.quarter_injective
      rw [← A.quarter_comm,hy,A.ambient.fixed_apply]
    exact ⟨⟨y,hm⟩,Subtype.ext hy⟩

end Conjugation
end Curvature.Heat.ClosedForm
