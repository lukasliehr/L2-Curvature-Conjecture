import Curvature.Optical.Massive.Graph.Gradient
import Curvature.Optical.Massive.Flat.Derivative

/-!
# A single Fourier operator with the additional covector index

For `st:fd110-1:graph`, read the two rows of the gradient in the
Hilbert sum. This gives a map into a Sobolev space of the
differentiated block at order zero and at order minus one half.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Graph.Derivative

open Sobolev (L2Class Hs Gradient axis)
open Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    {C₀ h η C a b : ℝ} {D : Block W} {P : Small C₀ h η}
    (R : Derivative D P a b C)

def out : Hs b 2 W →L[ℂ] Hs a 2 (Gradient 2 W) :=
  ∑ i, (Flat.matrix a (Block.insert (axis i))).comp (R.G i)

theorem out_le (u : Hs b 2 W) : ‖R.out u‖ ≤ (2*C) * ‖u‖ := by
  have he (i : Fin 2) : ‖Flat.matrix a (Block.insert (axis i)) (R.G i u)‖ ≤ C * ‖u‖ :=
    (Flat.matrix_bound (Block.insert (W := W) (axis i)) (R.G i u)).trans
      ((mul_le_of_le_one_left (norm_nonneg (R.G i u)) (insert_le (W := W) i)).trans
      ((R.G i).le_of_opNorm_le (R.bound i) u))
  rw [out,Fin.sum_univ_two,add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (he 0) (he 1)).trans_eq (by ring))

theorem out_test (u : Hs b 2 W) (φ : Test 2 ℂ) (i : Fin 2) :
    (complexInjection a (R.out u)).val φ i =
      (D.weakGrad P.toPlane i (physical R.nonneg u)).val φ := by
  rw [out,Fin.sum_univ_two,add_apply,map_add]
  simp only [ContinuousLinearMap.comp_apply,Submodule.coe_add,Pi.add_apply,Flat.matrix_test,
    R.equation,PiLp.add_apply,Block.insert_axis]
  fin_cases i <;> simp

theorem out_smooth (u : Hs b 2 W) {f : Sharp.X → W} (hf : ContDiff ℝ ∞ f)
    (he : ⇑(Hs.physical R.nonneg u) =ᵐ[volume] f) :
    complexInjection a (R.out u) =
    L1Loc.injection (L1Loc.ofFunction ℂ (D.grad_smooth P.toPlane hf).continuous.locallyIntegrable) := by
  have hh : physical R.nonneg u = L1Loc.ofFunction ℂ hf.continuous.locallyIntegrable :=
    L1Loc.ext ((physical_ae R.nonneg u).trans (he.trans (L1Loc.repr_ofFunction ℂ _).symm))
  refine Subtype.ext (funext fun φ => PiLp.ext fun i => ?_)
  rw [out_test,hh,D.weakGrad_smooth P.toPlane i hf,
    L1Loc.injection_ofFunction,L1Loc.injection_ofFunction]
  have hi := (D.grad_smooth P.toPlane hf).continuous.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    (μ := volume) φ.continuous φ.hasCompactSupport
  let T : Gradient 2 W →L[ℂ] W := PiLp.proj 2 (fun _ : Fin 2 => W) i
  exact (integral_congr_ae
    (Eventually.of_forall fun x => (T.map_smul (φ x) (D.grad P.toPlane f x)).symm)).trans
      (T.integral_comp_comm hi)

end Curvature.Optical.Massive.Graph.Derivative
