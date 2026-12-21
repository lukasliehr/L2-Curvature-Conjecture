import Curvature.Weighted.Elliptic.MixedInverse.Spaces
import Curvature.Weighted.Elliptic.Lapse.Basic
import Curvature.Weighted.Elliptic.UniformCentral

/-!
# The physical source as a graph over the central weighted space

For `st:fd016-2:lapse`, use the physical norm of w times the
source as the first summand. In this direction the inverse estimate
does not lose an additional chart comparison factor.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) {V : M → ℝ}

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def centralRead : A.CentralSpace →ₗ[ℝ] A.Space 0 (-5/2) where
  toFun y := A.sourceClass (A.central_mem y).1
  map_add' x y := by
    refine A.space_ext ((A.sourceClass_repr (A.central_mem (x+y)).1).trans
      ((A.central_add x y).trans ?_))
    exact (((A.sourceClass_repr (A.central_mem x).1).add
      (A.sourceClass_repr (A.central_mem y).1)).symm.trans (A.repr_add hg _ _).symm)
  map_smul' t y := by
    refine A.space_ext ((A.sourceClass_repr (A.central_mem (t • y)).1).trans
      ((A.central_smul t y).trans ?_))
    exact ((A.sourceClass_repr (A.central_mem y).1).const_smul t).symm.trans
      (A.repr_smul hg _ _).symm

theorem centralRead_repr (y : A.CentralSpace) :
    A.repr (A.centralRead y) =ᵐ[A.μ] A.centralRepr y :=
  A.sourceClass_repr (A.central_mem y).1

def sourceGraph : MixedInverse.Graph (A.Space 0 (-5/2)) A.CentralSpace where
  read := A.centralRead
  size y := eLpNorm (fun p => A.w p * A.repr y p) 2 A.μ
  extra y := eLpNorm (A.repr y) 4 A.μ
  injective := by
    intro x y he
    exact A.central_ext ((A.centralRead_repr x).symm.trans
      ((congrArg (fun u : A.Space 0 (-5/2) => A.repr u) he).eventuallyEq.trans (A.centralRead_repr y)))
  lift y hy := by
    have hu := A.mem_repr (by decide : 0 ≤ 2) y
    have hm : A.CentralY (A.repr y) := ⟨A.source_repr y,hu.1.measurable hg,hy⟩
    exact ⟨A.toCentral hm,A.space_ext ((A.centralRead_repr _).trans (A.central_repr hm))⟩
  norm x := A.central_norm_of_ae x (A.centralRead_repr x).symm

theorem sourceGraph_forward (hV : A.Potential V) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ x, A.sourceGraph.size (A.centralLinear hV x) ≤ K * ‖x‖ₑ := by
  let c := A.sourceCost A.Λ (-5/2)
  let d := A.forwardCost A.Λ A.Qg A.Gc (eLpNorm (fun p => A.w p * V p) 2 A.μ)
  refine ⟨c*d,ENNReal.mul_lt_top (A.sourceCost_finite _ _)
    (A.forwardCost_finite A.Λ A.Qg_finite A.Gc_finite hV.weighted.2),fun x => ?_⟩
  have he := A.source_reverse (-5/2)
    ((A.mem_repr (by decide : 0 ≤ 2) (A.J hV x)).1.measurable hg)
  simp only [show (-(-5/2:ℝ)-3/2)=1 by norm_num,Real.rpow_one,← A.norm_eq] at he
  have hf := (A.forward hV (A.mem_repr le_rfl x)).2
  rw [← A.norm_eq_of_ae hg _ (A.J_repr hV x),← A.norm_eq] at hf
  rw [mul_assoc]
  exact he.trans (mul_le_mul_right hf _)

end Curvature.Weighted.Elliptic.AtlasData
