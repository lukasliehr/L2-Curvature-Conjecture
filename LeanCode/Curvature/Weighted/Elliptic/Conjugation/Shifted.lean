import Curvature.Weighted.Elliptic.Conjugation.Corrections

/-!
# Shifted domains and sources

For `st:weighted-elliptic-b:conjugation` (4) first formulate the
exact change of weight for any continuous realizations of the
central operator and the zero-potential operator.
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

def domainPower (p : ℝ) : A.Space 2 (-1/2) ≃L[ℝ] A.Space 2 (p-1/2) :=
  A.weightIso hg le_rfl (by ring : p-1/2 = -1/2+p)

def sourcePower (p : ℝ) : A.Space 0 (-5/2) ≃L[ℝ] A.Space 0 (p-5/2) :=
  A.weightIso hg (by decide : 0 ≤ 2) (by ring : p-5/2 = -5/2+p)

theorem domainPower_repr (p : ℝ) (x : A.Space 2 (-1/2)) :
    A.repr (A.domainPower p x) =ᵐ[A.μ] A.power p (A.repr x) :=
  A.weightIso_repr hg le_rfl (by ring : p-1/2 = -1/2+p) x

theorem sourcePower_repr (p : ℝ) (x : A.Space 0 (-5/2)) :
    A.repr (A.sourcePower p x) =ᵐ[A.μ] A.power p (A.repr x) :=
  A.weightIso_repr hg (by decide : 0 ≤ 2) (by ring : p-5/2 = -5/2+p) x

theorem domainPower_inverse (p : ℝ) (x : A.Space 2 (p-1/2)) :
    A.repr ((A.domainPower p).symm x) =ᵐ[A.μ] A.power (-p) (A.repr x) :=
  A.weightIso_inverse hg le_rfl (by ring : p-1/2 = -1/2+p) x

theorem sourcePower_inverse (p : ℝ) (x : A.Space 0 (p-5/2)) :
    A.repr ((A.sourcePower p).symm x) =ᵐ[A.μ] A.power (-p) (A.repr x) :=
  A.weightIso_inverse hg (by decide : 0 ≤ 2) (by ring : p-5/2 = -5/2+p) x

variable {V : M → ℝ} (L Z : A.CentralOperator)

def family (p : ℝ) := polynomial L (A.correction₁ Z) (A.correction₂ Z) p

theorem family_repr (hL : A.Represents V L) (hZ : A.Represents 0 Z)
    (p : ℝ) (x : A.Space 2 (-1/2)) :
    A.repr (A.family L Z p x) =ᵐ[A.μ] A.power (-p) (operator hg V (A.power p (A.repr x))) := by
  refine EventuallyEq.trans ?_ (A.conjugate p V (A.mem_repr le_rfl x).1).symm
  let a := A.correction₁ Z x
  let b := A.correction₂ Z x
  change A.repr (L x + p • a + p^2 • b) =ᵐ[A.μ] _
  filter_upwards [A.repr_add hg (L x + p • a) (p^2 • b),A.repr_add hg (L x) (p • a),
    A.repr_smul hg p a,A.repr_smul hg (p^2) b,hL x,
    A.correction₁_repr Z hZ x,A.correction₂_repr Z hZ x] with y he h₁ h₂ h₃ h₄ h₅ h₆
  rw [he,Pi.add_apply,h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₄]
  dsimp only [a,b]
  rw [h₅,h₆]
  rfl

def shifted (p : ℝ) : A.Space 2 (p-1/2) →L[ℝ] A.Space 0 (p-5/2) :=
  (A.sourcePower p).toContinuousLinearMap.comp ((A.family L Z p).comp
    (A.domainPower p).symm.toContinuousLinearMap)

theorem shifted_on_power (p : ℝ) (x : A.Space 2 (-1/2)) :
    A.shifted L Z p (A.domainPower p x) = A.sourcePower p (A.family L Z p x) := by
  change A.sourcePower p (A.family L Z p ((A.domainPower p).symm (A.domainPower p x))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem family_eq (p : ℝ) :
    A.family L Z p = (A.sourcePower p).symm.toContinuousLinearMap.comp
      ((A.shifted L Z p).comp (A.domainPower p).toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro x
  change _ = (A.sourcePower p).symm (A.shifted L Z p (A.domainPower p x))
  rw [A.shifted_on_power,ContinuousLinearEquiv.symm_apply_apply]

theorem shifted_repr (hV : Green.LocalLp A.μ univ 2 V) (hL : A.Represents V L)
    (hZ : A.Represents 0 Z) (p : ℝ) (x : A.Space 2 (p-1/2)) :
    A.repr (A.shifted L Z p x) =ᵐ[A.μ] operator hg V (A.repr x) := by
  obtain ⟨y,rfl⟩ := (A.domainPower p).surjective x
  rw [A.shifted_on_power]
  refine (A.sourcePower_repr p _).trans (EventuallyEq.trans ?_
    (operator_congr hg hV (A.mem_repr le_rfl (A.domainPower p y)).1
      EventuallyEq.rfl (A.domainPower_repr p y)).symm)
  filter_upwards [A.family_repr L Z hL hZ p y] with a ha
  rw [CoreAtlas.power,ha,CoreAtlas.power,← mul_assoc,← Real.rpow_add (A.w_pos a),
    add_neg_cancel,Real.rpow_zero,one_mul]

end AtlasData
end Curvature.Weighted.Elliptic
