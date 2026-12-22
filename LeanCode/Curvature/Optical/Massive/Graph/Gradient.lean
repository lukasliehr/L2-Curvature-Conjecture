import Curvature.Optical.Massive.Graph.Model
import Curvature.Optical.Massive.Blocks.Sobolev

/-!
# From Fourier order one to the area gradient graph

For `st:fd110-1:graph`, place the two differentiated components
back into their area L² space. The resulting bounded map, paired
with the value map, sends the Fourier compact core to the classical
graph and hence the whole Fourier space to its closure.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph

open Sharp (X)
open Sobolev (L2Class Hs Gradient axis)
open Sobolev.VectorDistribution

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {C₀ h η C : ℝ} {D : Block W} {P : Small C₀ h η}

theorem insert_le (a : Fin 2) : ‖(Block.insert (axis a) : W →L[ℂ] Gradient 2 W)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  fin_cases a <;> simp [Block.insert_axis]

namespace Derivative

variable [CompleteSpace W] (R : Derivative D P 0 1 C)

local notation "V" => Area P.toPlane W
local notation "G₀" => Area P.toPlane (Gradient 2 W)

def component (i : Fin 2) : Hs 1 2 W →L[ℂ] V :=
  (zero P).symm.toContinuousLinearMap.comp (R.G i)

omit [FiniteDimensional ℂ W] in
theorem component_le (u : Hs 1 2 W) (i : Fin 2) : ‖R.component i u‖ ≤ 2 * (C * ‖u‖) :=
  (unzero_le P (R.G i u)).trans (mul_le_mul_of_nonneg_left
    ((R.G i).le_of_opNorm_le (R.bound i) u) (by norm_num))

omit [FiniteDimensional ℂ W] in
theorem component_smooth (u : Hs 1 2 W) {f : X → W} (hf : ContDiff ℝ ∞ f)
    (he : ⇑(Hs.physical zero_le_one u) =ᵐ[volume] f) (i : Fin 2) :
    ⇑(R.component i u) =ᵐ[P.area] fun x => D.grad P.toPlane f x i := by
  have hh : physical zero_le_one u = L1Loc.ofFunction ℂ hf.continuous.locallyIntegrable :=
    L1Loc.ext ((physical_ae zero_le_one u).trans (he.trans (L1Loc.repr_ofFunction ℂ _).symm))
  have hz : L1Loc.injection (localClass P.leaf (R.component i u)) =
      D.weakGrad P.toPlane i (L1Loc.ofFunction ℂ hf.continuous.locallyIntegrable) := by
    rw [← zero_injection,← hh,← R.equation]
    exact congrArg (complexInjection 0) ((zero P).apply_symm_apply _)
  rw [D.weakGrad_smooth P.toPlane i hf] at hz
  have hv := L1Loc.injection_injective hz
  apply P.plane.ae_iff.mpr
  refine (localClass_ae P.leaf (R.component i u)).symm.trans ?_
  rw [hv]
  exact L1Loc.repr_ofFunction ℂ
    (((contDiff_piLp 2).mp (D.grad_smooth P.toPlane hf) i).continuous.locallyIntegrable)

def assemble : Hs 1 2 W →L[ℂ] G₀ :=
  ∑ i, ((Block.insert (axis i)).compLpL 2 P.area).comp (R.component i)

theorem assemble_le (u : Hs 1 2 W) : ‖R.assemble u‖ ≤ 4 * C * ‖u‖ := by
  have he (i : Fin 2) : ‖(Block.insert (axis i)).compLp (R.component i u)‖ ≤ 2 * (C * ‖u‖) :=
    ((Block.insert (W := W) (axis i)).norm_compLp_le (R.component i u)).trans
      ((mul_le_of_le_one_left (norm_nonneg (R.component i u)) (insert_le (W := W) i)).trans
        (R.component_le u i))
  rw [assemble,Fin.sum_univ_two,add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (he 0) (he 1)).trans_eq (by ring))

theorem assemble_smooth (u : Hs 1 2 W) {f : X → W} (hf : ContDiff ℝ ∞ f)
    (he : ⇑(Hs.physical zero_le_one u) =ᵐ[volume] f) :
    ⇑(R.assemble u) =ᵐ[P.area] D.grad P.toPlane f := by
  rw [assemble,Fin.sum_univ_two,add_apply]
  change ⇑((Block.insert (axis 0)).compLp (R.component 0 u) +
    (Block.insert (axis 1)).compLp (R.component 1 u)) =ᵐ[P.area] _
  filter_upwards [Lp.coeFn_add ((Block.insert (axis 0)).compLp (R.component 0 u))
      ((Block.insert (axis 1)).compLp (R.component 1 u)),
      (Block.insert (axis 0)).coeFn_compLp (R.component 0 u),
      (Block.insert (axis 1)).coeFn_compLp (R.component 1 u),
      R.component_smooth u hf he 0,R.component_smooth u hf he 1] with x hx h₀ h₁ g₀ g₁
  rw [hx,Pi.add_apply,h₀,h₁,g₀,g₁]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Block.insert_axis]

def pair : Hs 1 2 W →L[ℂ] WithLp 2 (V × G₀) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
    ((write P zero_le_one).prod R.assemble)

theorem pair_mem (u : Hs 1 2 W) : R.pair u ∈ D.gradGraph P.toPlane := by
  have hc : IsClosed {v | R.pair v ∈ D.gradGraph P.toPlane} :=
    (D.compactGrad P.toPlane).isClosed_topologicalClosure.preimage R.pair.continuous
  refine closure_minimal ?_ hc (physical_dense zero_le_one u)
  rintro v ⟨f,hf,hk,he⟩
  change R.pair v ∈ closure (D.compactGrad P.toPlane : Set _)
  apply subset_closure
  exact ⟨f,hf,hk,(unread_ae P _).trans (P.plane.ae_iff.mpr he),R.assemble_smooth v hf he⟩

def graphMap : Hs 1 2 W →L[ℂ] D.gradGraph P.toPlane :=
  R.pair.codRestrict _ R.pair_mem

theorem graphMap_value (u : Hs 1 2 W) :
    D.include₁ P.toPlane (R.graphMap u) = write P zero_le_one u := rfl

theorem graphMap_le (u : Hs 1 2 W) : ‖R.graphMap u‖ ≤ (2 + 4*C) * ‖u‖ := by
  have hv := write_le P zero_le_one u
  have hg := R.assemble_le u
  have he : ‖R.graphMap u‖ ≤ ‖write P zero_le_one u‖ + ‖R.assemble u‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [D.gradGraph_norm]
    change ‖write P zero_le_one u‖^2 + ‖R.assemble u‖^2 ≤ _
    nlinarith only [mul_nonneg (norm_nonneg (write P zero_le_one u)) (norm_nonneg (R.assemble u))]
  exact he.trans ((add_le_add hv hg).trans_eq (by ring))

end Derivative
end Curvature.Optical.Massive.Graph
