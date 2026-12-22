import Curvature.Optical.Massive.Graph.Area
import Curvature.Optical.Massive.Graph.Maximal

/-!
# Maximal distributional domain and uniqueness for both Fourier orders

Lemma `st:fd110-1:graph`. A distributional L² pair belongs to the
adjoint of the compact core, which the two shifted surjections identify
with the closed graph. For a datum of negative order the difference
of two solutions has L² image and hence lies in that graph.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X)
open Sobolev (L2Class Hs)
open Sobolev.VectorDistribution

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η C a b : ℝ} {D : Block W} {P : Small C₀ h η}

local notation "V" => Area P.toPlane W
local notation "Tc" => LinearPMap.closure (D.core P.toPlane)

namespace Models

variable (M : Models D P C) (hd : D.Clifford)
include M hd

theorem maximal {z w : V} : Solves D P z w ↔ (z,w) ∈ (Tc).graph := by
  constructor
  · intro hs
    rw [← (M.selfAdjoint hd).2.1]
    exact hs.adjoint hd
  · intro he
    have hh := M.plus.solves (M.plus.area.symm (w + Complex.I • z))
    rw [M.closure_value hd he,M.plus.area.apply_symm_apply,add_sub_cancel_right] at hh
    exact hh

theorem operator_solves (u : D.gradGraph P.toPlane) :
    Solves D P (D.include₁ P.toPlane u) (operator D P u) :=
  (M.maximal hd).mpr (operator_graph hd u)

variable {c : ℂ}

theorem shift_injective (hc : c = Complex.I ∨ c = -Complex.I) :
    Function.Injective (shift Tc c) := by
  rcases hc with rfl | rfl
  · exact (M.selfAdjoint hd).2.2.1.1
  · exact (M.selfAdjoint hd).2.2.2.1

theorem homogeneous (hc : c = Complex.I ∨ c = -Complex.I) {z : V}
    (hs : Solves D P z (-(c • z))) : z = 0 := by
  obtain ⟨u,hu,hu'⟩ := (Tc).mem_graph_iff.mp ((M.maximal hd).mp hs)
  change u.val = z at hu
  change Tc u = -(c • z) at hu'
  have he : shift Tc c u = shift Tc c 0 := by
    rw [LinearPMap.map_zero,shift_apply,hu,hu',neg_add_cancel]
  exact hu.symm.trans (congrArg Subtype.val (M.shift_injective hd hc he))

theorem unique_area (S : Shifted D P a b c) (hc : c = Complex.I ∨ c = -Complex.I)
    (f : Hs a 2 W) {z : V}
    (he : D.weakExpr P.toPlane (localClass P.leaf z) +
      c • L1Loc.injection (localClass P.leaf z) = complexInjection a f) :
    z = write P S.nonneg (S.e.symm f) := by
  have hh := S.equation (S.e.symm f)
  rw [S.e.apply_symm_apply,← physical_as S.nonneg] at hh
  apply sub_eq_zero.mp
  apply M.homogeneous hd hc
  erw [Solves,map_neg,map_smul,map_sub,map_neg,map_smul,map_sub,map_sub,write_local]
  have h := he.trans hh
  rw [smul_sub]
  rw [eq_sub_of_add_eq h]
  abel

theorem unique (S : Shifted D P a b c) (hc : c = Complex.I ∨ c = -Complex.I)
    (f : Hs a 2 W) (u : L1Loc 2 ℂ W) (hu : MemLp u.repr 2 volume)
    (he : D.weakExpr P.toPlane u + c • L1Loc.injection u = complexInjection a f) :
    u = physical S.nonneg (S.e.symm f) := by
  let z := (read P).symm (hu.toLp _)
  have hz : localClass P.leaf z = u := by
    apply L1Loc.ext
    refine (localClass_ae P.leaf z).trans ((read_ae P z).symm.trans ?_)
    rw [show read P z = hu.toLp _ from (read P).apply_symm_apply _]
    exact hu.coeFn_toLp
  rw [← hz] at he ⊢
  rw [M.unique_area hd S hc f he,write_local]

theorem unique_L2 (S : Shifted D P a b c) (hc : c = Complex.I ∨ c = -Complex.I)
    (f : Hs a 2 W) (z : L2Class 2 W)
    (he : let u := L1Loc.ofFunction ℂ ((Lp.memLp z).locallyIntegrable (by norm_num))
      D.weakExpr P.toPlane u + c • L1Loc.injection u = complexInjection a f) :
    z = Hs.physical S.nonneg (S.e.symm f) := by
  let hv := (Lp.memLp z).locallyIntegrable (by norm_num)
  let u := L1Loc.ofFunction ℂ hv
  have hu : u.repr =ᵐ[volume] z := L1Loc.repr_ofFunction ℂ hv
  have hz := M.unique hd S hc f u ((Lp.memLp z).ae_eq hu.symm) he
  apply Lp.ext
  refine hu.symm.trans ?_
  rw [hz]
  exact physical_ae _ _

end Models
end Curvature.Optical.Massive.Graph
