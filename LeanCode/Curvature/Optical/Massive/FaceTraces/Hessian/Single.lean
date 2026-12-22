import Curvature.Optical.Massive.Slice.Negative.Basic
import Curvature.Optical.Massive.Graph.Uniqueness
import Curvature.Optical.Massive.Hessian

/-!
# Inversion on the added covector slot

At a time where the input has one spatial derivative and the
curvature product lies in L², apply the distributional Hessian
identity. The ordinary L² output is then the full order-one inverse
on the differentiated block.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sobolev (L2Class Hs Gradient)
open Sobolev.VectorDistribution
open Graph (physical physical_as Models)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
    {C₀ h η C : ℝ} {D : Block W} {P : Small C₀ h η}

omit [FiniteDimensional ℂ W] in
private theorem pivot_eq {p : L2Class 2 W} {f : Hs 1 2 W}
    (he : Hs.physical zero_le_one f = p) :
    complexInjection 0 ((Hs.zeroEquiv 2 W).symm p) =
      L1Loc.injection (physical zero_le_one f) := by
  rw [← physical_as le_rfl]
  refine congrArg L1Loc.injection (L1Loc.ext ?_)
  refine (Graph.physical_ae le_rfl _).trans ?_
  rw [Hs.physical_zero,LinearIsometryEquiv.apply_symm_apply,← he]
  exact (Graph.physical_ae _ _).symm

theorem single_hessian (hd : D.Clifford) (M : Models D P C) (N : Models D.extra P C)
    (p : L2Class 2 W) (f : Hs 1 2 W) (he : Hs.physical zero_le_one f = p)
    (k : L2Class 2 (Gradient 2 W))
    (hk : ⇑k =ᵐ[volume] fun x => P.gauss x • Hessian.C D
      (Hs.physical zero_le_one (M.plus.e.symm ((Hs.zeroEquiv 2 W).symm p)) x)) :
    Hs.physical zero_le_one (N.plus.e.symm (M.gradient.out f +
      (Hs.zeroEquiv 2 (Gradient 2 W)).symm k)) = M.R₀ p := by
  let F := M.plus.e.symm ((Hs.zeroEquiv 2 W).symm p)
  let G := physical le_rfl (M.gradient.out F)
  have hf : D.weakExpr P.toPlane (physical zero_le_one F) +
      Complex.I • L1Loc.injection (physical zero_le_one F) =
      L1Loc.injection (physical zero_le_one f) := by
    rw [physical_as,← M.plus.equation]
    dsimp only [F]
    rw [ContinuousLinearEquiv.apply_symm_apply,pivot_eq he]
  have hG (i : Fin 2) (φ : Test 2 ℂ) :
      (D.weakGrad P.toPlane i (physical zero_le_one F)).val φ =
        (L1Loc.injection G).val φ i := by
    dsimp only [G]
    rw [physical_as,M.gradient.out_test]
  have hr : Hessian.grad P.toPlane D (L1Loc.injection (physical zero_le_one f)) =
      complexInjection 0 (M.gradient.out f) := by
    refine Subtype.ext (funext fun φ => PiLp.ext fun i => ?_)
    rw [Hessian.grad_apply,Hessian.component_ordinary,M.gradient.out_test]
  have hk' : Hessian.scalar (Hessian.gauss_smooth P.toPlane)
      (Hessian.matrix (Hessian.C D) (L1Loc.injection (physical zero_le_one F))) =
      complexInjection 0 ((Hs.zeroEquiv 2 (Gradient 2 W)).symm k) := by
    obtain ⟨hl,hh⟩ := Hessian.scalar_matrix_ordinary (Hessian.gauss_smooth P.toPlane)
      (Hessian.C D) ((Lp.memLp (Hs.physical zero_le_one F)).locallyIntegrable (by norm_num))
    rw [← physical_as le_rfl]
    refine hh.trans (congrArg L1Loc.injection (L1Loc.ext ?_))
    refine (L1Loc.repr_ofFunction ℂ hl).trans (hk.symm.trans ?_)
    have hx := Graph.physical_ae le_rfl ((Hs.zeroEquiv 2 (Gradient 2 W)).symm k)
    rw [Hs.physical_zero,LinearIsometryEquiv.apply_symm_apply] at hx
    exact hx.symm
  have hh := Hessian.represented P.toPlane hd Complex.I (physical zero_le_one F)
    (physical zero_le_one f) G hf hG
  rw [hr,hk',← map_add] at hh
  have hh' := N.unique hd.extra N.plus (Or.inl rfl) _ G
    ((Lp.memLp _).ae_eq (Graph.physical_ae le_rfl (M.gradient.out F)).symm) hh
  apply Lp.ext
  refine (Graph.physical_ae _ _).symm.trans ?_
  rw [← hh',M.R₀_apply,← Hs.physical_zero]
  exact Graph.physical_ae le_rfl (M.gradient.out F)

end Curvature.Optical.Massive.FaceTraces
