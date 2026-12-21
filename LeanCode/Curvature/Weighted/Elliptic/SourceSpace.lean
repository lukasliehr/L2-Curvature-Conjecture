import Curvature.Weighted.Elliptic.SourceSpace.Estimate
import Curvature.Weighted.Elliptic.SourceSpace.Weighted

/-!
# The Jacobi source spaces at weaker weights

Step 1 for the source spaces in `st:a3-jacobi:weaker`. The real
Banach space `A.Y δ` has the prescribed norm `A.yNorm δ` on
a.e. classes. The central inclusion is a continuous injective
linear map with the same representative. The bound holds also
at the limiting lower weight δ = −1/2.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData

set_option synthInstance.maxHeartbeats 80000

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) {δ : ℝ} (hd : -1/2 ≤ δ)

def includeY (hd : -1/2 ≤ δ) : A.CentralSpace →ₗ[ℝ] A.Y δ where
  toFun x := A.toY δ (A.central_to_y hd (A.central_mem x))
  map_add' x y := by
    refine A.y_ext δ ((A.y_repr δ _).trans ((A.central_add x y).trans ?_))
    exact (((A.y_repr δ _).add (A.y_repr δ _)).symm.trans (A.y_add δ _ _).symm)
  map_smul' c x := by
    refine A.y_ext δ ((A.y_repr δ _).trans ((A.central_smul c x).trans ?_))
    exact (((A.y_repr δ _).const_smul c).symm.trans (A.y_smul δ _ _).symm)

theorem includeY_repr (x : A.CentralSpace) :
    A.yRepr δ (A.includeY hd x) =ᵐ[A.μ] A.centralRepr x :=
  A.y_repr δ (A.central_to_y hd (A.central_mem x))

theorem includeY_bound :
    ∃ C : ℝ, ∀ x : A.CentralSpace, ‖A.includeY hd x‖ ≤ C * ‖x‖ := by
  obtain ⟨C,_,hc,h⟩ := A.y_bound hd
  refine ⟨C.toReal,fun x => ?_⟩
  have he := h (A.central_mem x)
  rw [← A.y_norm_of_ae δ _ (A.includeY_repr hd x),← A.central_norm] at he
  simpa only [ENNReal.toReal_mul,toReal_enorm] using!
    ENNReal.toReal_mono (ENNReal.mul_ne_top hc.ne enorm_lt_top.ne) he

def inclusionY (hd : -1/2 ≤ δ) : A.CentralSpace →L[ℝ] A.Y δ :=
  (A.includeY hd).mkContinuous (A.includeY_bound hd).choose (A.includeY_bound hd).choose_spec

theorem inclusionY_injective : Function.Injective (A.inclusionY hd) := by
  intro x y he
  apply A.central_ext
  have h : A.includeY hd x = A.includeY hd y := he
  exact (A.includeY_repr hd x).symm.trans ((congrArg (A.yRepr δ) h).eventuallyEq.trans
    (A.includeY_repr hd y))

theorem inclusionY_repr (x : A.CentralSpace) :
    A.yRepr δ (A.inclusionY hd x) =ᵐ[A.μ] A.centralRepr x := A.includeY_repr hd x

end Curvature.Weighted.Elliptic.AtlasData
