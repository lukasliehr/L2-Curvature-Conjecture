import Curvature.Registration.Prefix.JetEnergy.Mixed
import Curvature.ScalarRegion.ConnectionProducts.Units

/-!
# Spatial contraction against every derivative slot

Part 19, `jet:energy`, Step 2. First use the scalar estimate on
each contracted matrix entry of the actual array, then apply the
sixteen matrix units. The atom coefficients and the smallness
parameter are unchanged when the number of derivative slots increases.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Registration

open ScalarRegion.ConnectionProducts
open Extension.Classical (Choices Setup)
open Regional.Contraction (entryField)
open Tensor (curvatureAction_apply)

namespace UnitSlab

variable (R : UnitSlab true) (q : ℕ)

theorem spatial_continuous : Continuous (fun p => ‖spatialProduct R.C (R.W q) p‖) := by
  have he (p : R.M) : ‖spatialProduct R.C (R.W q) p‖ =
      √(∑ J, (spatialProduct R.C (R.W q) p Fin.elim0 J) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _),norm_sq,Fintype.sum_subsingleton _ Fin.elim0]
  simp_rw [he]
  refine (continuous_finsetSum _ fun J _ => Continuous.pow ?_ 2).sqrt
  simp only [spatialProduct,Matrix.sum_apply,curvatureAction_apply,Finset.univ_eq_empty,
    Finset.sum_empty,zero_sub,dz,matrixD,Matrix.of_apply,W,jet_component]
  exact continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => (R.C.smooth_A i.succ k (J j)).mdifferentiable.continuous.mul
      ((R.w_smooth q (Function.update J j k)).directional
      (R.C.smooth i.succ)).mdifferentiable.continuous).neg

end UnitSlab

namespace Prefix.Jets

def entryFactor (F : FamilyConstants) (M : ℝ) :=
  ENNReal.ofReal (max 1 (max F.C' M)) * (ENNReal.ofReal (4*π) + 1)

def spatialFactor (F : FamilyConstants) (M : ℝ) (j : ℕ) :=
  16 * rank j * entryFactor F M

theorem spatialFactor_lt_top (F : FamilyConstants) (M : ℝ) (j : ℕ) :
    spatialFactor F M j < ⊤ := by
  unfold spatialFactor entryFactor rank
  finiteness

namespace Setting

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : NormalizedInput s cStar Cext M η} {ι : Type*}
    {P : Family.Registered W F A.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} (h : Setting A P j ηE ME) (i : ι)

include h

theorem spatial_entry (q : ℕ) (u v : Slot) :
    (P.I i).entryNorm ((P.I i).cap.R.w q) u v ≤ entryFactor F M * (P.I i).Y (q+1) := by
  have hη : η ≤ 1 := A.toSignedReference.size.2
  have h₁ : 4*π*η ≤ 4*π := mul_le_of_le_one_right (by positivity) hη
  have h₂ : η^2 ≤ 1 := pow_le_one₀ h.size.1.le hη
  rw [entryFactor,mul_assoc,add_mul]
  exact ((h.strip i q).entry u v).trans (mul_le_mul_right (add_le_add
    (mul_le_mul' (ENNReal.ofReal_le_ofReal h₁) ((P.I i).face_le_Y q))
    (mul_le_mul' (ENNReal.ofReal_le_one.mpr h₂) ((P.I i).energy_le_Y q))) _)

theorem spatial {q : ℕ} (hq : q+1 ≤ j) :
    (P.I i).Mixed
      (fun p => ‖spatialProduct (P.I i).cap.R.C ((P.I i).cap.R.W q) p‖)
      (2 * (spatialFactor F M j * (P.I i).Y (q+1))) := by
  let I := P.I i
  let R := I.cap.R
  have hm (u v) : AEStronglyMeasurable (entryField R.C u v (R.w q)) (R.dV.restrict I.D) :=
    (Regional.Contraction.pair_continuous R.C (R.w_near q I.D)
      (x := fun p k => R.C.A k.succ p u v)
      (fun k => (R.C.smooth_A k.succ u v).mdifferentiable.continuous.continuousOn)).aestronglyMeasurable
      I.compactD.measurableSet
  have he := covariant_product R.C (R.W q) (R.w q)
    (fun J p => (jet_component R.C q J p).symm) hm (h.spatial_entry i q)
  refine Family.Base.Mixed.bulk (R.spatial_continuous q) (he.trans ?_)
  rw [spatialFactor,mul_assoc (16 * _)]
  exact mul_le_mul_left (mul_le_mul_right (Nat.cast_le.mpr (by omega)) _) _

end Setting
end Prefix.Jets
end Curvature.Registration
