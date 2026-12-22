import Curvature.Optical.Massive.FaceTraces.Hessian.Control
import Curvature.Optical.Massive.FaceTraces.Matrix

/-!
# Recovering the corrected gradient from the actual Hessian

The two tensor terms are first placed in spatial order one. Only
then are the contraction matrices applied in fixed components.
No covariant derivative is commuted across the correction matrix.
-/

open Filter MeasureTheory Set TopologicalSpace Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces

open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
open Graph (Models)

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L]
    {C₀ h η s C T : ℝ} (F : Face C₀ h η s E L) (hc : h + η ≤ (2*C₀)⁻¹)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W] {D : Block W}

def integratedCost (D : Block W) (C₀ C T : ℝ) :=
  let Q := hessianCost D C₀ C * ((1+4*T)+1)
  Q + (Q + 2*T) + T + T

omit [CompleteSpace W] in
theorem integratedCost_one (D : Block W) (h₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hT : 0 ≤ T) :
    1 ≤ integratedCost D C₀ C T := by
  have hh := hessianCost_one D h₀ hC
  unfold integratedCost
  dsimp only
  nlinarith only [hh,hT,mul_nonneg (zero_le_one.trans hh) hT]

private theorem gradient_control {Y Y' : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Y']
    {p : Time s → Y} {g : Time s → Y'} {R : ℝ≥0∞} {A B U : ℝ}
    (hp : Control p R A) (hg : MemLp g 2 (intervalMeasure s)) (hb : ENNReal.ofReal B ≤ R)
    (hu : 0 ≤ U) (hn : eLpNorm g 2 (intervalMeasure s) ≤ ENNReal.ofReal U *
      (eLpNorm p 2 (intervalMeasure s) + ENNReal.ofReal B)) :
    Control g R (U * (A + 1)) := by
  refine ⟨hg,mul_nonneg hu (add_nonneg hp.nonneg zero_le_one),hn.trans ?_⟩
  rw [ENNReal.ofReal_mul hu,ENNReal.ofReal_add hp.nonneg zero_le_one,ENNReal.ofReal_one,
    mul_assoc,add_mul,one_mul]
  exact mul_le_mul_right (add_le_add hp.bound hb) _

theorem integrated (hd : D.Clifford) (hC : 1 ≤ C)
    (M : ∀ t, Models D ((F.family hc).slice t) C)
    (N : ∀ t, Models D.extra ((F.family hc).slice t) C)
    {p : Time s → L2Class 2 W} (hp : Continuous p) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ t, eLpNorm (Hs.physical zero_le_one
      ((M t).plus.e.symm ((Hs.zeroEquiv 2 W).symm (p t)))) ⊤ volume ≤ ENNReal.ofReal B)
    (Λ : Gradient 2 W →L[ℂ] Gradient 2 W) (hΛ : ‖Λ‖ ≤ 2)
    (p₁ : Time s → Hs 1 2 W) (hm : MemLp p₁ 2 (intervalMeasure s))
    {w w' : Time s → Hs 1 2 (Gradient 2 W)}
    (hw : Control w (eLpNorm p₁ 2 (intervalMeasure s) + ENNReal.ofReal B) T)
    (hw' : Control w' (eLpNorm p₁ 2 (intervalMeasure s) + ENNReal.ofReal B) T)
    (he : ∀ᵐ t ∂intervalMeasure s, p t = Hs.physical zero_le_one (p₁ t) +
      (D.A.comp Λ).compLpL 2 volume (Hs.physical zero_le_one (w t))) :
    ∃ g r : Time s → Hs 1 2 (Gradient 2 W),
      MemLp g 2 (intervalMeasure s) ∧ MemLp r 2 (intervalMeasure s) ∧
      (∀ᵐ t ∂intervalMeasure s, Hs.physical zero_le_one (g t) = (M t).R₀ (p t) ∧
        Hs.physical zero_le_one (r t) = (M t).R₀ (p t) -
          Λ.compLpL 2 volume (Hs.physical zero_le_one (w t))) ∧
      eLpNorm g 2 (intervalMeasure s) + eLpNorm r 2 (intervalMeasure s) +
        eLpNorm w 2 (intervalMeasure s) + eLpNorm w' 2 (intervalMeasure s) ≤
      ENNReal.ofReal (integratedCost D C₀ C T) *
        (eLpNorm p₁ 2 (intervalMeasure s) + ENNReal.ofReal B) := by
  let R := eLpNorm p₁ 2 (intervalMeasure s) + ENNReal.ofReal B
  have hp₁ : Control p₁ R 1 := ⟨hm,zero_le_one,by rw [ENNReal.ofReal_one,one_mul]; exact le_self_add⟩
  have hA : ‖D.A.comp Λ‖ ≤ 4 :=
    (D.A.opNorm_comp_le Λ).trans ((mul_le_mul (Graph.contraction_norm hd) hΛ
      (norm_nonneg _) (by norm_num)).trans (by norm_num))
  let p' := p₁ + fun t => Flat.matrix 1 (D.A.comp Λ) (w t)
  have hc' : Control p' R (1+4*T) := hp₁.add (hw.matrix _ hA)
  have ht : ∀ᵐ t ∂intervalMeasure s, Hs.physical zero_le_one (p' t) = p t := by
    filter_upwards [he] with t ht
    rw [ht]
    simp only [p',Pi.add_apply,map_add,matrix_physical]
  obtain ⟨g,hg,hge,hgn⟩ := hessian F hc hd hC M N hp hB hU p' hc'.mem ht
  have hG := gradient_control hc' hg (show ENNReal.ofReal B ≤ R from le_add_self)
    (zero_le_one.trans (hessianCost_one D F.one hC)) hgn
  have hR := hG.sub (hw.matrix Λ hΛ)
  refine ⟨g,_,hg,hR.mem,?_,hG.four hR hw hw'⟩
  filter_upwards [hge] with t ht
  exact ⟨ht,by simp only [Pi.sub_apply,map_sub,matrix_physical,ht]⟩

end Curvature.Optical.Massive.FaceTraces
