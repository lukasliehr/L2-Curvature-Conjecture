import Curvature.Strategy.Arrays
import Curvature.Bel.Q

/-!
# The Bel–Robinson tensor on a framed slab

Item (N5) of `st:strategyoftheproof:setting`. The orientation at each point is that of the
ordered frame and the left Hodge dual is used in both factors. The formulas are fibrewise
and hold at the caps with the smooth curvature values there.
-/

open Module Set
open scoped Manifold ContDiff
noncomputable section

namespace Curvature.Strategy

open Connection (sign)

local notation "A₄" => 𝓡∂ 4

namespace Slab

universe u
variable (S : Slab.{u})

/-- The curvature tensor on the four-dimensional tangent space. -/
def curvature (p : S.M) : Tensor (TangentSpace A₄ p) 0 4 := S.metric.jetTensor 0 p

/-- The left Hodge dual of the curvature for the orientation of the ordered frame. -/
def dualCurvature (p : S.M) : Tensor (TangentSpace A₄ p) 0 4 :=
  letI := tangent_finite A₄ p
  Bel.leftDual (S.metric.flat p) (S.frame p).orientation (S.curvature p)

/-- The Bel–Robinson tensor. -/
def Q (p : S.M) : Tensor (TangentSpace A₄ p) 0 4 :=
  letI := tangent_finite A₄ p
  Bel.Q (S.metric.flat p) (S.frame p).orientation (S.curvature p)

/-- The entries of the dual curvature in the frame. -/
def dualR : Fin 4 × Fin 4 × Fin 4 × Fin 4 → S.M → ℝ := fun a p =>
  Bel.entries (S.frame p) (S.dualCurvature p) a.1 a.2.1 a.2.2.1 a.2.2.2

theorem dualR_apply (a b c d : Fin 4) (p : S.M) :
    S.dualR (a,b,c,d) p = 1/2 * ∑ i, ∑ j, sign i * sign j *
      WeylArray.epsilon4 a b i j * S.R (i,j,c,d) p := by
  letI := tangent_finite A₄ p
  have hb : Observer.LorentzFrame (S.metric.flat p).toLinearMap (S.frame p) 0 := S.orthonormal p
  have h := Bel.entries_leftDual hb rfl (S.curvature p)
  refine (congrFun (congrFun (congrFun (congrFun h a) b) c) d).trans ?_
  rw [WeylArray.leftDual_apply]
  simp only [curvature,S.R_entries]
  rfl

/-- The components `R_α^λ_γ^σ R_βλδσ + *R_α^λ_γ^σ *R_βλδσ` in the frame. -/
theorem Q_entries (α β γ δ : Fin 4) (p : S.M) :
    Bel.entries (S.frame p) (S.Q p) α β γ δ =
      (∑ l, ∑ s, sign l * sign s * S.R (α,l,γ,s) p * S.R (β,l,δ,s) p) +
        ∑ l, ∑ s, sign l * sign s * S.dualR (α,l,γ,s) p * S.dualR (β,l,δ,s) p := by
  letI := tangent_finite A₄ p
  have hb : Observer.LorentzFrame (S.metric.flat p).toLinearMap (S.frame p) 0 := S.orthonormal p
  have h := Bel.Q_frame (o := (S.frame p).orientation) hb (S.curvature p)
  refine (congrFun (congrFun (congrFun (congrFun h α) β) γ) δ).trans ?_
  have hp (F : Curvature.Components) : Bel.part F F α β γ δ =
      ∑ l, ∑ s, sign l * sign s * F α l γ s * F β l δ s :=
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _
  refine (congrArg₂ (· + ·) (hp _) (hp _)).trans ?_
  simp only [curvature,S.R_entries]
  rfl

end Slab
end Curvature.Strategy
