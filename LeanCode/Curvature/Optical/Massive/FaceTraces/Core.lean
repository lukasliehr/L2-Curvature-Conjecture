import Curvature.Optical.Massive.FaceTraces.Bounds
import Curvature.Optical.Massive.FaceTraces.Hessian.Finish

/-!
# Integrated estimates for the corrected paths

Place both real covector products in order one before applying
the fixed endomorphism. The Hessian equation then gives the same
time-integrated estimate for the actual gradient and its correction.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform Module Manifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sharp (X Cutoff)
open Sobolev (L2Class Hs Gradient HasWeakGradient)
open Slice (half ChartEstimate)
open Graph (read Models)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {C₀ h η C K s b m : ℝ} {D : Block W}
    {E L' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace L'] [ChartedSpace E L'] [IsManifold 𝓘(ℝ,E) ∞ L']
    (F : Face C₀ h η s E L') (hc : h + η ≤ (2*C₀)⁻¹)
    {M : ∀ t, Models D ((F.family hc).slice t) C}
    {Λ : G W →L[ℂ] G W} {z : CovectorData s b}

def Integrated (v r w w' : Time s → H (G W)) (A : ℝ) :=
  ∃ g u y y' : Time s → V (G W),
    MemLp g 2 (intervalMeasure s) ∧ MemLp u 2 (intervalMeasure s) ∧
    MemLp y 2 (intervalMeasure s) ∧ MemLp y' 2 (intervalMeasure s) ∧
    (∀ᵐ t ∂intervalMeasure s, Hs.physical zero_le_one (g t) = v t ∧
      Hs.physical zero_le_one (u t) = r t ∧ Hs.physical zero_le_one (y t) = w t ∧
      Hs.physical zero_le_one (y' t) = w' t) ∧
    eLpNorm g 2 (intervalMeasure s) + eLpNorm u 2 (intervalMeasure s) +
      eLpNorm y 2 (intervalMeasure s) + eLpNorm y' 2 (intervalMeasure s) ≤ ENNReal.ofReal A

theorem System.integrated (S : System (F.family hc) M Λ z) (d : Data s W m)
    (z' : CovectorData s b) (hd : D.Clifford) (hC : 1 ≤ C)
    (N : ∀ t, Models D.extra ((F.family hc).slice t) C) (hΛ : ‖Λ‖ ≤ 2)
    (hb : 0 ≤ b) (hm : 0 ≤ m) {A : ℝ} (hA : 0 ≤ A)
    (ht : ∀ t, Pointwise (S.solution d t) (S.gradient d t) (S.correctedGradient d t) (A*m)) :
    Integrated (S.gradient d) (S.correctedGradient d)
      (fun t => tensor (z.z t) (S.solution d t)) (fun t => tensor (z'.z t) (S.solution d t))
      (finishCost D C₀ C b * (1+A) * m) := by
  obtain ⟨g,u,y,y',hg,hu,hy,hy',he,hn⟩ := finish F hc hd hC M N
    (S.input_continuous d) (mul_nonneg hA hm) (S.solution d) (S.solution_continuous d)
    (S.solution_eq d) (fun t => (ht t).bounds) Λ hΛ hb z z' d.p d.one d.mem d.ae (S.input_eq d)
  refine ⟨g,u,y,y',hg,hu,hy,hy',he,hn.trans ?_⟩
  have hh := zero_le_one.trans (finishCost_one D F.one hC hb)
  rw [mul_assoc,add_mul,one_mul,ENNReal.ofReal_mul hh,ENNReal.ofReal_add hm (mul_nonneg hA hm)]
  exact mul_le_mul_right (add_le_add d.bound le_rfl) _

end Curvature.Optical.Massive.FaceTraces
