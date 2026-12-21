import Curvature.Weighted.Elliptic.SourceSpace.Graph
import Curvature.Weighted.Elliptic.Source.Scalar

/-!
# The central source space

Use the graph of multiplication by the original manifold weight
inside the sum of L² and L⁴. Its norm is precisely the sum in the
mixed setting. Every finite representative gives a graph element,
and representatives differing on null sets give the same one.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) {u v : M → ℝ}

abbrev CentralSpace := ↥((SourceReading.standard A.μ).graph A.w)

theorem central_complete : CompleteSpace A.CentralSpace := inferInstance

def centralRepr (x : A.CentralSpace) : M → ℝ := x.val.snd

theorem central_agree (x : A.CentralSpace) :
    (x.val.fst : M → ℝ) =ᵐ[A.μ] fun p => A.w p * A.centralRepr x p := x.property

theorem central_norm (x : A.CentralSpace) : ‖x‖ₑ = A.centralYNorm (A.centralRepr x) := by
  rw [(SourceReading.standard A.μ).norm_eq A.w x,Lp.enorm_def,Lp.enorm_def,
    eLpNorm_congr_ae (A.central_agree x)]
  rfl

theorem central_mem (x : A.CentralSpace) : A.CentralY (A.centralRepr x) :=
  ⟨(Lp.memLp x.val.fst).ae_eq (A.central_agree x),Lp.memLp _⟩

theorem central_ext {x y : A.CentralSpace} (he : A.centralRepr x =ᵐ[A.μ] A.centralRepr y) :
    x = y := (SourceReading.standard A.μ).unique A.w he

def toCentral (hu : A.CentralY u) : A.CentralSpace := by
  refine ⟨WithLp.toLp 1 (hu.1.toLp _,hu.2.toLp _),?_⟩
  refine hu.1.coeFn_toLp.trans ?_
  exact hu.2.coeFn_toLp.symm.mono fun p hp => congrArg (A.w p * ·) hp

theorem central_repr (hu : A.CentralY u) : A.centralRepr (A.toCentral hu) =ᵐ[A.μ] u :=
  hu.2.coeFn_toLp

theorem central_iff :
    A.CentralY u ↔ ∃ x : A.CentralSpace, A.centralRepr x =ᵐ[A.μ] u := by
  refine ⟨fun h => ⟨A.toCentral h,A.central_repr h⟩,?_⟩
  rintro ⟨x,hx⟩
  exact ⟨(A.central_mem x).1.ae_eq (hx.mono fun p hp => congrArg (A.w p * ·) hp),
    (A.central_mem x).2.ae_eq hx⟩

theorem central_norm_of_ae (x : A.CentralSpace) (h : A.centralRepr x =ᵐ[A.μ] u) :
    ‖x‖ₑ = A.centralYNorm u := by
  rw [A.central_norm,centralYNorm,centralYNorm,eLpNorm_congr_ae h]
  exact congrArg (· + _) (eLpNorm_congr_ae (h.mono fun p hp => congrArg (A.w p * ·) hp))

theorem central_add (x y : A.CentralSpace) :
    A.centralRepr (x+y) =ᵐ[A.μ] A.centralRepr x + A.centralRepr y :=
  Lp.coeFn_add _ _

theorem central_smul (c : ℝ) (x : A.CentralSpace) :
    A.centralRepr (c • x) =ᵐ[A.μ] c • A.centralRepr x :=
  Lp.coeFn_smul _ _

end Curvature.Weighted.Elliptic.AtlasData
