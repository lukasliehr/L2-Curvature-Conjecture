import Curvature.Optical.Massive.Correction.Bulk
import Curvature.Optical.Massive.FaceTraces.Ordinary

/-!
# Resolving the two differentiated equations

The corrected inverse and the bulk Fourier theorem may have selected
their models with different numerical bounds. The distributional
equations identify their gradients on the original H¹ domain. On a
common full measure set of times this suffices to invert the ordinary
shift and identify the final error in the actual bulk space.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Correction

open Sharp (X time slab Cutoff)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Fourier.ProductL2 (slice slice_of_ae)
open Besov (Bulk mem_admissible)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open FaceTraces (G H V grad B)
open Graph (Models)
open Sobolev.VectorDistribution (complexInjection_injective)

variable {s C₀ h η C K L : ℝ} {W Y : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {D : Block W} {P : Small C₀ h η} (hd : D.Clifford)

theorem grad_eq (M : Models D P C) (N : Models D P K) (u : V W) :
    grad M u = grad N u := by
  have he : M.gradient.out u = N.gradient.out u := by
    refine complexInjection_injective 0 (Subtype.ext (funext fun φ => PiLp.ext fun i => ?_))
    rw [M.gradient.out_test,N.gradient.out_test]
  exact congrArg (Hs.zeroEquiv 2 (G W)) he

include hd in
theorem resolve_slice (M : Models D P C)
    (p : H W) (u v : H (G W)) (ξ : V W)
    (hu : u = grad M ξ + v)
    (hp : D.A.compLpL 2 volume u + Complex.I • Hs.physical zero_le_one ξ = p) :
    M.R₀ (p - D.A.compLpL 2 volume v) = u - v := by
  have he : p - D.A.compLpL 2 volume v = (B M).symm ξ := by
    rw [← hp,hu,map_add,FaceTraces.shift_apply M hd]
    abel
  rw [he,← FaceTraces.grad_B,ContinuousLinearEquiv.apply_symm_apply,hu,add_sub_cancel_right]

variable {χ : Cutoff} {F : Family C₀ h η s} {J : W →ₗᵢ[ℝ] Y}
    {M : ∀ t, Models D (F.slice t) C} {R : Bulk s W →L[ℂ] Bulk s (G W)}

def error (D : Block W) (R : Bulk s W →L[ℂ] Bulk s (G W)) (v : Bulk s (G W)) :=
  R (contract D.A v) - v

include hd in
theorem resolve (hR : Besov.Conclusion χ F M L J R)
    (N : ∀ t, Models D (F.slice t) K)
    (p : Bulk s W) (u v : Bulk s (G W)) (ξ : Time s → V W)
    (hu : ∀ᵐ t ∂intervalMeasure s, slice volume u t = grad (N t) (ξ t) + slice volume v t)
    (hp : ∀ᵐ t ∂intervalMeasure s, D.A.compLpL 2 volume (slice volume u t) +
      Complex.I • Hs.physical zero_le_one (ξ t) = slice volume p t) :
    R p = u + error D R v := by
  have he : u - v = R (p - contract D.A v) := by
    apply (hR.slice_eq _ _).mpr
    filter_upwards [hu,hp,slice_sub u v,slice_sub p (contract D.A v),slice_contract D.A v]
      with t hut hpt ht ht' ha
    rw [ht,ht',ha,Besov.areaR_eq]
    exact (resolve_slice hd (M t) _ _ _ (ξ t) (hut.trans
      (congrArg (· + slice volume v t) (grad_eq (N t) (M t) _))) hpt).symm
  rw [map_sub] at he
  unfold error
  rw [show u = R p - R (contract D.A v) + v from sub_eq_iff_eq_add.mp he]
  abel

include hd in
theorem error_estimate (hR : Besov.Conclusion χ F M L J R) (v : Bulk s (G W)) :
    Xq χ .two (error D R v) ≤ (ENNReal.ofReal L * 2 + 1) * Xq χ .two v := by
  have hb : ‖D.A‖ₑ ≤ 2 := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (Graph.contraction_norm hd)).trans_eq (by norm_num)
  refine (fourier_sub χ _ _).trans ?_
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add ((hR.fourier _).trans (mul_le_mul_right
    ((fourier_contract χ _ _).trans (mul_le_mul_left hb _)) _)) le_rfl

end Curvature.Optical.Massive.Correction
