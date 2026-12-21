import Curvature.Weighted.Elliptic.MixedInverse.Lift
import Curvature.Weighted.Elliptic.XSpace
import Curvature.Weighted.Elliptic.SourceSpace
import Curvature.Weighted.Elliptic.Critical

/-!
# Projection of the mixed spaces onto their weighted classes

Both source conventions and the common domain use the abstract
graph construction. The size of an extra component is evaluated
on the Borel representative of the underlying weighted class.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData
open MixedInverse (Graph)
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (δ : ℝ)

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

def mixedDomain : MixedInverse.Graph (A.Space 2 δ) (A.XSpace δ) where
  read := {
    toFun x := x.val.fst
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  size x := ‖x‖ₑ
  extra x := A.fourth (A.repr x)
  injective := by
    intro x y he
    exact A.xSpace_ext (hg := hg) (congrArg (fun u : A.Space 2 δ => A.repr u) he).eventuallyEq
  lift x hx := by
    obtain ⟨u,hu⟩ := (A.exists_reprX hg).mp
      (show A.MemX δ (A.repr x) from ⟨A.mem_repr le_rfl x,hx⟩)
    exact ⟨u,A.space_ext hu⟩
  norm x := (A.xNorm_eq x).trans (congrArg (· + A.fourth (A.reprX x)) (A.norm_eq x.val.fst).symm)

def mixedSource : MixedInverse.Graph (A.Space 0 (δ-2)) (A.Y δ) where
  read := {
    toFun y := y.val.fst
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  size y := ‖y‖ₑ
  extra y := eLpNorm (A.repr y) 4 A.μ
  injective := by
    intro x y he
    exact A.y_ext δ ((A.y_agree δ x).symm.trans
      ((congrArg (fun u : A.Space 0 (δ-2) => A.repr u) he).eventuallyEq.trans (A.y_agree δ y)))
  lift y hy := by
    have hu := A.mem_repr (by decide : 0 ≤ 2) y
    obtain ⟨u,h⟩ := (A.y_mem_iff δ).mp (show A.MemY δ (A.repr y) from
      ⟨hu,hu.1.measurable hg,hy⟩)
    exact ⟨u,A.space_ext ((A.y_agree δ u).trans h)⟩
  norm y := (A.y_norm_of_ae δ y (A.y_agree δ y).symm).trans
    (congrArg (· + eLpNorm (A.repr y.val.fst) 4 A.μ) (A.norm_eq y.val.fst).symm)

theorem mixedDomain_read (x : A.XSpace δ) :
    A.repr ((A.mixedDomain δ).read x) = A.reprX x := rfl

theorem mixedSource_read (y : A.Y δ) :
    A.repr ((A.mixedSource δ).read y) =ᵐ[A.μ] A.yRepr δ y := A.y_agree δ y

end Curvature.Weighted.Elliptic.AtlasData
