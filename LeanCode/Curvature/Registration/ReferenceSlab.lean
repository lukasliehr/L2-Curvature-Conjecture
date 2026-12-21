import Curvature.Registration.ReferenceSlab.Restrictions
import Curvature.Registration.ReferenceSlab.Estimates
import Curvature.Cartan.Represented

/-!
# Reference developments of prescribed size

Definition `st:global-maximal:reference`. The branch family is
selected before the nine boost entries receive their sources.
Each entry may have its own label space and its own coefficient,
but all use the same frame and potential, including at the caps.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup ReferenceData)
local notation "b₄" => (EuclideanSpace.basisFun (Fin 4) ℝ)
universe u v
variable {terminal : Bool} {n : ℕ} {R : UnitSlab.{u} terminal}

/-- A representation with births selected from the fixed phases. -/
structure UnitRepresentation (ph : Fin n → UnitPhase R) (C₀ : ℝ) (φ : R.M → ℝ) where
  sources : UnitSources.{u,v} ph
  family : Cartan.PhaseFamily R.cartan C₀ sources.ν
  retains : sources.Retains family
  coefficient : Cartan.Coefficients sources.ν
  represents : family.Represents b₄ coefficient R.J.carrier φ

def UnitSlab.boost (R : UnitSlab terminal) (a i : Spatial) (p : R.M) :=
  R.potential.B a p 0 i.succ

set_option linter.checkUnivs false in
/-- The selected datum, oriented clock, and numerical parameters
are fixed independently of the spectral source spaces. -/
structure ReferenceSlab {c : Choices} {s : Setup c} (D : ReferenceData s)
    (terminal : Bool) (C η : ℝ) where
  R : UnitSlab.{u} terminal
  cap : R.Cap D
  n : ℕ
  phases : Fin n → UnitPhase R
  bounds : R.ReferenceBounds phases C η
  representation : ∀ a i : Spatial,
    UnitRepresentation.{u,v} phases (Real.sqrt C) (R.boost a i)
  budget : (∑ a, ∑ i, (representation a i).coefficient.budget) ≤ ENNReal.ofReal (C * η)

end Curvature.Registration
