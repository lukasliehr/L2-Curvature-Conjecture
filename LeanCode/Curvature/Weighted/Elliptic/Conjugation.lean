import Curvature.Weighted.Elliptic.Conjugation.Shifted
import Curvature.Weighted.Elliptic.Forward

/-!
# Weight conjugation for the scalar Jacobi operator

`st:weighted-elliptic-b:conjugation`. Multiplication by the given
weight powers changes both indices by the same real number. The
two correction operators depend on the metric and the weight alone.
Their bounds depend only on the indicated atlas and metric data.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Conjugation
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg)
    {V : M → ℝ} (hV : A.Potential V)

def firstCorrection : A.CentralOperator := A.correction₁ (A.J A.zero_potential)

def secondCorrection : A.CentralOperator := A.correction₂ (A.J A.zero_potential)

theorem firstCorrection_repr (x : A.Space 2 (-1/2)) :
    A.repr (A.firstCorrection x) =ᵐ[A.μ] A.B₁ (A.repr x) :=
  A.correction₁_repr _ (A.J_repr A.zero_potential) x

theorem secondCorrection_repr (x : A.Space 2 (-1/2)) :
    A.repr (A.secondCorrection x) =ᵐ[A.μ] A.B₂ (A.repr x) :=
  A.correction₂_repr _ (A.J_repr A.zero_potential) x

theorem correction_estimates :
    let B := A.forwardCost A.Λ A.Qg A.Gc 0
    (‖A.firstCorrection‖ₑ ≤ A.cost₁ B ∧ ‖A.secondCorrection‖ₑ ≤ A.cost₂ B) ∧
      A.cost₁ B < ⊤ ∧ A.cost₂ B < ⊤ :=
  ⟨A.correction_bound _ A.J_zero_norm,
    A.costs_finite (A.forwardCost_finite A.Λ A.Qg_finite A.Gc_finite (by simp))⟩

def conjugated (p : ℝ) : A.CentralOperator :=
  polynomial (A.J hV) A.firstCorrection A.secondCorrection p

def shiftedJ (p : ℝ) : A.Space 2 (p-1/2) →L[ℝ] A.Space 0 (p-5/2) :=
  A.shifted (A.J hV) (A.J A.zero_potential) p

theorem conjugated_repr (p : ℝ) (x : A.Space 2 (-1/2)) :
    A.repr (A.conjugated hV p x) =ᵐ[A.μ]
      A.power (-p) (operator hg V (A.power p (A.repr x))) :=
  A.family_repr _ _ (A.J_repr hV) (A.J_repr A.zero_potential) p x

theorem shiftedJ_repr (p : ℝ) (x : A.Space 2 (p-1/2)) :
    A.repr (A.shiftedJ hV p x) =ᵐ[A.μ] operator hg V (A.repr x) :=
  A.shifted_repr _ _ (A.source_local hV.weighted).1
    (A.J_repr hV) (A.J_repr A.zero_potential) p x

theorem conjugated_eq (p : ℝ) :
    A.conjugated hV p = (A.sourcePower p).symm.toContinuousLinearMap.comp
      ((A.shiftedJ hV p).comp (A.domainPower p).toContinuousLinearMap) :=
  A.family_eq _ _ p

theorem conjugated_difference (p q : ℝ) :
    ‖A.conjugated hV p - A.conjugated hV q‖ ≤
      |p-q| * (‖A.firstCorrection‖ + (|p|+|q|) * ‖A.secondCorrection‖) :=
  difference _ _ _ p q

end AtlasData
end Curvature.Weighted.Elliptic
