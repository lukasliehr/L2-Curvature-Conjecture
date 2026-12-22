import Curvature.Optical.Massive.FaceTraces.Hessian.Integrated
import Curvature.Optical.Massive.FaceTraces.Product

/-!
# All four integrated bounds on the face

The two covector data use the same common bound. Both products have
order one before applying the fixed endomorphism. The representatives
are identified simultaneously on a full time set.
-/

open Filter MeasureTheory Set TopologicalSpace Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sobolev (L2Class Hs Gradient HasWeakGradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Graph (Models)

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L]
    {C₀ h η s C Z₀ B : ℝ} (F : Face C₀ h η s E L) (hc : h + η ≤ (2*C₀)⁻¹)

attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] {D : Block W}

def finishCost (D : Block W) (C₀ C Z₀ : ℝ) :=
  integratedCost D C₀ C (bulkTensorCost * (Z₀ + Z₀))

omit [CompleteSpace W] in
theorem finishCost_one (D : Block W) (h₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hZ₀ : 0 ≤ Z₀) :
    1 ≤ finishCost D C₀ C Z₀ :=
  integratedCost_one D h₀ hC (mul_nonneg bulkTensorCost_nonneg (add_nonneg hZ₀ hZ₀))

private theorem control_tensor (hs : s ∈ Ioc 0 1) (u : Time s → V W) (huc : Continuous u)
    (hB : 0 ≤ B)
    (hu : ∀ t, ∃ g : H (G W), HasWeakGradient ⊤ (Hs.physical zero_le_one (u t)) g ∧
      MemLp g 4 volume ∧ eLpNorm (Hs.physical zero_le_one (u t)) ⊤ volume ≤ ENNReal.ofReal B ∧
      eLpNorm g 4 volume ≤ ENNReal.ofReal B)
    (hZ₀ : 0 ≤ Z₀) (z : CovectorData s Z₀) (R : ℝ≥0∞) :
    ∃ w : Time s → V (G W), Control w (R + ENNReal.ofReal B) (bulkTensorCost * (Z₀ + Z₀)) ∧
      ∀ᵐ t ∂intervalMeasure s, Hs.physical zero_le_one (w t) = tensor (z.z t) (u t) := by
  obtain ⟨w,hw,he,hn⟩ := bulk_tensor hs z.continuous z.smooth z.mem z.ae huc hZ₀ hB z.half hu
  refine ⟨w,⟨hw,mul_nonneg bulkTensorCost_nonneg (add_nonneg hZ₀ hZ₀),hn.trans ?_⟩,he⟩
  rw [ENNReal.ofReal_mul bulkTensorCost_nonneg,ENNReal.ofReal_add hZ₀ hZ₀]
  exact mul_le_mul' (mul_le_mul_right (add_le_add z.bound le_rfl) _) le_add_self

theorem finish (hd : D.Clifford) (hC : 1 ≤ C)
    (M : ∀ t, Models D ((F.family hc).slice t) C)
    (N : ∀ t, Models D.extra ((F.family hc).slice t) C)
    {p : Time s → H W} (hp : Continuous p) (hB : 0 ≤ B)
    (u : Time s → V W) (huc : Continuous u)
    (hue : ∀ t, u t = (M t).plus.e.symm ((Hs.zeroEquiv 2 W).symm (p t)))
    (hu : ∀ t, ∃ g : H (G W), HasWeakGradient ⊤ (Hs.physical zero_le_one (u t)) g ∧
      MemLp g 4 volume ∧ eLpNorm (Hs.physical zero_le_one (u t)) ⊤ volume ≤ ENNReal.ofReal B ∧
      eLpNorm g 4 volume ≤ ENNReal.ofReal B)
    (Λ : G W →L[ℂ] G W) (hΛ : ‖Λ‖ ≤ 2) (hZ₀ : 0 ≤ Z₀)
    (z z' : CovectorData s Z₀) (p₀ : Time s → H W) (p₁ : Time s → V W)
    (hm : MemLp p₁ 2 (intervalMeasure s))
    (he : ∀ᵐ t ∂intervalMeasure s, Hs.physical zero_le_one (p₁ t) = p₀ t)
    (hadd : ∀ t, p t = p₀ t + (D.A.comp Λ).compLpL 2 volume (tensor (z.z t) (u t))) :
    ∃ g r w w' : Time s → V (G W),
      MemLp g 2 (intervalMeasure s) ∧ MemLp r 2 (intervalMeasure s) ∧
      MemLp w 2 (intervalMeasure s) ∧ MemLp w' 2 (intervalMeasure s) ∧
      (∀ᵐ t ∂intervalMeasure s, Hs.physical zero_le_one (g t) = (M t).R₀ (p t) ∧
        Hs.physical zero_le_one (r t) = (M t).R₀ (p t) - Λ.compLpL 2 volume (tensor (z.z t) (u t)) ∧
        Hs.physical zero_le_one (w t) = tensor (z.z t) (u t) ∧
        Hs.physical zero_le_one (w' t) = tensor (z'.z t) (u t)) ∧
      eLpNorm g 2 (intervalMeasure s) + eLpNorm r 2 (intervalMeasure s) +
        eLpNorm w 2 (intervalMeasure s) + eLpNorm w' 2 (intervalMeasure s) ≤
      ENNReal.ofReal (finishCost D C₀ C Z₀) *
        (eLpNorm p₁ 2 (intervalMeasure s) + ENNReal.ofReal B) := by
  let R := eLpNorm p₁ 2 (intervalMeasure s)
  obtain ⟨w,hw,hwe⟩ := control_tensor F.time u huc hB hu hZ₀ z R
  obtain ⟨w',hw',hwe'⟩ := control_tensor F.time u huc hB hu hZ₀ z' R
  have hU (t) : eLpNorm (Hs.physical zero_le_one
      ((M t).plus.e.symm ((Hs.zeroEquiv 2 W).symm (p t)))) ⊤ volume ≤ ENNReal.ofReal B := by
    rw [← hue]
    obtain ⟨_,_,_,ha,_⟩ := hu t
    exact ha
  have hmod : ∀ᵐ t ∂intervalMeasure s, p t = Hs.physical zero_le_one (p₁ t) +
      (D.A.comp Λ).compLpL 2 volume (Hs.physical zero_le_one (w t)) := by
    filter_upwards [he,hwe] with t ht ht'
    rw [ht,ht',hadd]
  obtain ⟨g,r,hg,hr,hgr,hn⟩ := integrated F hc hd hC M N hp hB hU Λ hΛ p₁ hm hw hw' hmod
  refine ⟨g,r,w,w',hg,hr,hw.mem,hw'.mem,?_,hn⟩
  filter_upwards [hgr,hwe,hwe'] with t ht ht' ht''
  exact ⟨ht.1,by rw [ht.2,ht'],ht',ht''⟩

end Curvature.Optical.Massive.FaceTraces
