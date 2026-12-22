import Curvature.Optical.Massive.Rows.Distribution
import Curvature.Sobolev.VectorDistribution.Complex

/-!
# Two orders of the massive perturbation

Lemma `st:fd110-1:graph`. Record the quantitative operator estimates
in the fixed frame. At either order the input has an actual local
representative, but the output need only have a distributional
interpretation. The same constant controls both operators.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X)
open Sobolev (Hs)
open Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

def physical {a : ℝ} (ha : 0 ≤ a) (u : Hs a 2 W) : L1Loc 2 ℂ W :=
  L1Loc.ofFunction ℂ ((Lp.memLp (Hs.physical ha u)).locallyIntegrable (by norm_num))

theorem physical_ae {a : ℝ} (ha : 0 ≤ a) (u : Hs a 2 W) :
    (physical ha u).repr =ᵐ[volume] Hs.physical ha u :=
  L1Loc.repr_ofFunction ℂ ((Lp.memLp (Hs.physical ha u)).locallyIntegrable (by norm_num))

theorem physical_injection {a : ℝ} (ha : 0 ≤ a) (u : Hs a 2 W) :
    L1Loc.injection (physical ha u) = complexInjection a u :=
  (complexInjection_physical ha u).symm

theorem order_nonneg {a : ℝ} (ha : a = 0 ∨ a = -(1/2)) : 0 ≤ a+1 := by
  rcases ha with rfl | rfl <;> norm_num

variable [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]

structure Inputs (D : Block W) {C₀ h η : ℝ} (P : Small C₀ h η)
    (C : ℝ) {a : ℝ} (ha : a = 0 ∨ a = -(1/2)) : Prop where
  perturbation : ∃ T : Hs (a+1) 2 W →L[ℂ] Hs a 2 W, ‖T‖ ≤ C*(h+η) ∧
    ∀ u, complexInjection a (T u) =
      D.weakExpr P.toPlane (physical (order_nonneg ha) u) -
      ∑ i, post (D.row i) (weakAxisL i (physical (order_nonneg ha) u))
  gradient : ∀ i, ∃ G : Hs (a+1) 2 W →L[ℂ] Hs a 2 W, ‖G‖ ≤ C ∧
    ∀ u, complexInjection a (G u) = D.weakGrad P.toPlane i (physical (order_nonneg ha) u)

end Curvature.Optical.Massive.Graph
