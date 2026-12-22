import Curvature.Optical.Massive.Slice.Gauss
import Curvature.Optical.Massive.Hessian.Distribution
import Curvature.Optical.Massive.Flat.Derivative

/-!
# Curvature on a bounded vector field of order one

Contract against a fixed unit vector and apply the scalar estimate.
Reconstruction in an orthonormal basis costs at most the dimension
of the block, independent of the metric and of the slice.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice

open Sharp (X Cutoff)
open Sobolev (Hs Gradient HasWeakGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open Initial.PlanarMultipliers
open Initial.ForcedStrip.Norms (Horizontal Represents testProduct testProduct_apply)
open Initial.ForcedStrip.Measurable (testMap)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {C₀ h η : ℝ} (P : Small C₀ h η)

theorem matrix_scalar (A : W →L[ℂ] ℂ) (u : Hs 1 2 W) :
    Represents (fun x => A (Hs.physical zero_le_one u x)) (Flat.matrix 1 A u) := by
  have hl := (Lp.memLp (Hs.physical zero_le_one u)).locallyIntegrable (by norm_num)
  refine ⟨locallyIntegrableOn_univ.mp (A.locallyIntegrableOn_comp (hl.locallyIntegrableOn _)),Subtype.ext (funext fun φ => ?_)⟩
  rw [Flat.matrix_test,complexInjection_apply,Hs.action_physical zero_le_one,
    L1Loc.injection_ofFunction]
  have hi := hl.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  change A (∫ x, φ x • Hs.physical zero_le_one u x) = _
  rw [← A.integral_comp_comm hi]
  exact integral_congr_ae (.of_forall fun x => map_smul A _ _)

theorem component (χ : Cutoff) (A : W →L[ℂ] ℂ) (hA : ‖A‖ ≤ 1) (u : Hs 1 2 W)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ x ∂volume, ‖Hs.physical zero_le_one u x‖ ≤ M) :
    ∃ w : Horizontal (-(1/2)), ‖w‖ ≤ scalarCost C₀ * η * (M + ‖u‖) ∧
      ∀ φ, (complexInjection (-(1/2)) w).val φ =
        A ((Hessian.scalar (Hessian.gauss_smooth P.toPlane) (complexInjection 1 u)).val φ) := by
  let v := Flat.matrix 1 A u
  have hv : ‖v‖ ≤ ‖u‖ :=
    (Flat.matrix_bound A u).trans (mul_le_of_le_one_left (norm_nonneg u) hA)
  have he := physical zero_le_one (matrix_scalar A u)
  have hvb : ∀ᵐ x ∂volume, ‖Hs.physical zero_le_one v x‖ ≤ M := by
    filter_upwards [he,hb] with x hx hx'
    rw [show Hs.physical zero_le_one v x = A (Hs.physical zero_le_one u x) from hx]
    exact (A.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans hx')
  obtain ⟨w,hw,hn⟩ := scalar P χ v hM hvb
  refine ⟨w,hn.trans (mul_le_mul_of_nonneg_left (add_le_add_right hv M)
    (mul_nonneg (scalarCost_nonneg P.positive.le) P.bounds.size.1)),fun φ => ?_⟩
  have hrep := represents (u := v) (f := ⇑(Hs.physical zero_le_one v)) zero_le_one .rfl
  rw [complexInjection_apply,hw.action,Hessian.scalar_apply,← Flat.matrix_test,
    complexInjection_apply,hrep.action]
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp only [Graph.Perturbation.test_apply,Pi.mul_apply,Planar.Multiplier.coeff]
    ring

private def send (b : W) : ℂ →L[ℂ] W := (ContinuousLinearMap.id ℂ ℂ).smulRight b

omit [CompleteSpace W] in
private theorem send_le (b : W) (hb : ‖b‖ = 1) : ‖send b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  change ‖z • b‖ ≤ _
  rw [norm_smul,hb,mul_one,one_mul]

variable [FiniteDimensional ℂ W]

def vectorCost (C₀ : ℝ) (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :=
  (Module.finrank ℂ W : ℝ) * scalarCost C₀

theorem vector (χ : Cutoff) (u : Hs 1 2 W) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂volume, ‖Hs.physical zero_le_one u x‖ ≤ M) :
    ∃ z : Hs (-(1/2)) 2 W, ‖z‖ ≤ vectorCost C₀ W * η * (M + ‖u‖) ∧
      complexInjection (-(1/2)) z =
        Hessian.scalar (Hessian.gauss_smooth P.toPlane) (complexInjection 1 u) := by
  let e := stdOrthonormalBasis ℂ W
  have hc := fun i => component P χ (innerSL ℂ (e i))
    ((innerSL_apply_norm (𝕜 := ℂ) _).trans (e.norm_eq_one i)).le u hM hb
  choose w hw hw' using hc
  refine ⟨∑ i, Flat.matrix (-(1/2)) (send (e i)) (w i),?_,?_⟩
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      (Flat.matrix_bound (send (e i)) (w i)).trans ((mul_le_of_le_one_left
        (norm_nonneg _) (send_le _ (e.norm_eq_one i))).trans (hw i))).trans_eq ?_)
    simp only [vectorCost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_assoc]
  refine Subtype.ext (funext fun φ => ?_)
  rw [map_sum,Submodule.coe_sum,Finset.sum_apply]
  simp only [Flat.matrix_test,hw']
  exact e.sum_repr' _

theorem curvature (χ : Cutoff) (A : W →L[ℂ] V) (u : Hs 1 2 W) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂volume, ‖Hs.physical zero_le_one u x‖ ≤ M) :
    ∃ z : Hs (-(1/2)) 2 V, ‖z‖ ≤ ‖A‖ * vectorCost C₀ W * η * (M + ‖u‖) ∧
      complexInjection (-(1/2)) z =
        Hessian.scalar (Hessian.gauss_smooth P.toPlane) (Hessian.matrix A (complexInjection 1 u)) := by
  obtain ⟨w,hw,he⟩ := vector P χ u hM hb
  refine ⟨Flat.matrix (-(1/2)) A w,(Flat.matrix_bound A w).trans
    ((mul_le_mul_of_nonneg_left hw (norm_nonneg A)).trans_eq (by simp only [mul_assoc])),?_⟩
  refine Subtype.ext (funext fun φ => ?_)
  rw [Flat.matrix_test,he,Hessian.scalar_apply,Hessian.scalar_apply,Hessian.matrix_apply]

end Curvature.Optical.Massive.Slice
