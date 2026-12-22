import Curvature.Optical.Massive.Graph.Pairing
import Curvature.Optical.Massive.Graph.Testing
import Curvature.Optical.Massive.Graph.Model

/-!
# Every weak solution in area L² belongs to the adjoint graph

For `st:fd110-1:graph`, first test the equation against a compact
smooth section. The identity on the smooth core extends in the
*input* variable by continuity into distributions. This argument
does not require a smooth approximation converging in graph norm.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X)
open Sobolev Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [r : NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η : ℝ} {D : Block W} {P : Small C₀ h η}

local notation "V" => Area P.toPlane W

theorem solves_core (D : Block W) (P : Small C₀ h η) (f : (D.core P.toPlane).domain) :
    Solves D P f.val (D.core P.toPlane f) := by
  obtain ⟨u,hu,_,he,hv⟩ := (D.mem_graph_core P.toPlane).mp ((D.core P.toPlane).mem_graph f)
  rw [Solves,localClass_smooth hu he,D.weakExpr_smooth P.toPlane hu,
    localClass_smooth (D.expr_smooth P.toPlane hu) hv]

theorem Solves.formal {z w : V} (hs : Solves D P z w) (hd : D.Clifford)
    (φ : (D.core P.toPlane).domain) : ⟪D.core P.toPlane φ,z⟫_ℂ = ⟪φ.val,w⟫_ℂ := by
  obtain ⟨u,hu,hk,hf⟩ := (D.mem_core P.toPlane).mp φ.property
  let e := stdOrthonormalBasis ℂ W
  let B := Pairing.pair P hu hk e
  have hc : IsClosed {y : V | ⟪D.core P.toPlane φ,y⟫_ℂ =
      B (D.weakExpr P.toPlane (localClass P.leaf y))} :=
    isClosed_eq (continuous_const.inner continuous_id)
      ((Pairing.pair_continuous P hu hk e).comp (expr_continuous D P))
  have he : ⟪D.core P.toPlane φ,z⟫_ℂ = B (D.weakExpr P.toPlane (localClass P.leaf z)) := by
    refine closure_minimal ?_ hc (D.dense_core P.toPlane z)
    intro y hy
    let ψ : (D.core P.toPlane).domain := ⟨y,hy⟩
    change ⟪D.core P.toPlane φ,ψ.val⟫_ℂ =
      Pairing.pair P hu hk e (D.weakExpr P.toPlane (localClass P.leaf ψ.val))
    rw [show D.weakExpr P.toPlane (localClass P.leaf ψ.val) = _ from solves_core D P ψ,
      Pairing.pair_area P hu hk e hf]
    exact hd.core_formalAdjoint P.toPlane φ ψ
  rw [he,show D.weakExpr P.toPlane (localClass P.leaf z) = _ from hs]
  exact Pairing.pair_area P hu hk e hf w

theorem Solves.adjoint {z w : V} (hs : Solves D P z w) (hd : D.Clifford) :
    (z,w) ∈ (D.core P.toPlane).adjoint.graph := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (D.dense_core P.toPlane),
    Submodule.mem_adjoint_iff]
  intro a b hab
  obtain ⟨φ,ha,hb⟩ := (D.core P.toPlane).mem_graph_iff.mp hab
  rw [← show φ.val = a from ha,← show D.core P.toPlane φ = b from hb]
  exact sub_eq_zero.mpr (hs.formal hd φ)

end Curvature.Optical.Massive.Graph
