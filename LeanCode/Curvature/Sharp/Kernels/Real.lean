import Curvature.Sharp.Kernels.Gradient
import Curvature.Sharp.Resolution.Real

/-!
# Real band-limited lists

The real projection on every derivative slot is contractive
for the whole square sum. The derivative of the pointwise real
part agrees with this projected multiplier on the band.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient Hs axis classicalGradient kernel)
variable {N j : ℕ} {E : Type*} [NormedAddCommGroup E]
open Sobolev (Complexified embedL2)
open Sobolev.Complexified (realPart realPart_embed norm_realPart_le)

namespace Kernels

def realRow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Gradient 2 (Complexified E) →L[ℝ] Gradient 2 E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 fun i => realPart E (z i)
    map_add' := fun x y => PiLp.ext fun i => map_add _ (x i) (y i)
    map_smul' := fun c x => PiLp.ext fun i => map_smul _ c (x i) }

theorem realRow_norm [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (x : Gradient 2 (Complexified E)) : ‖realRow E x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_realPart_le (x i)) 2

end Kernels

def realBandGradient (N j : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : L2Class 2 E →L[ℝ] L2Class 2 (Gradient 2 E) :=
  (Kernels.realRow E).compLpL 2 volume ∘L
    (bandGradient N j (Complexified E)).restrictScalars ℝ ∘L embedL2

theorem Kernels.realRow_Lp [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : L2Class 2 (Gradient 2 (Complexified E))) :
    ‖(Kernels.realRow E).compLpL 2 volume v‖ ≤ ‖v‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(Kernels.realRow E).coeFn_compLpL v] with x hx
  rw [hx]
  exact Kernels.realRow_norm (v x)

theorem norm_realBandGradient (N j : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ‖realBandGradient N j E‖ ≤ kernelConstant N * scale j := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_pos (kernelConstant_pos N) (scale_pos j)).le
  intro u
  rw [realBandGradient,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  refine (Kernels.realRow_Lp _).trans ?_
  have hb := (bandGradient N j (Complexified E)).le_of_opNorm_le
    (norm_bandGradient N j (Complexified E)) (embedL2 u)
  rw [Sobolev.norm_embedL2] at hb
  exact hb

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u : L2Class 2 E}

def realRep (u : L2Class 2 E) : X → E := realPart E ∘ rep (embedL2 u)

namespace RealLocalized

variable (h : RealLocalized N j u)
include h

theorem rep_ae : realRep u =ᵐ[volume] u := by
  filter_upwards [Localized.rep_ae h,Sobolev.embedL2_ae u] with x he hx
  rw [realRep,Function.comp_apply,he,hx,realPart_embed]

theorem rep_smooth : ContDiff ℝ ∞ (realRep u) :=
  (realPart E).contDiff.comp (Localized.rep_smooth h)

theorem rep_bound (x : X) : ‖realRep u x‖ ≤ kernelConstant N * scale j * ‖u‖ := by
  have hb := Localized.rep_bound h x
  rw [Sobolev.norm_embedL2] at hb
  exact (norm_realPart_le (rep (embedL2 u) x)).trans hb

theorem infty : eLpNorm u ⊤ volume ≤ ENNReal.ofReal (kernelConstant N * scale j * ‖u‖) := by
  rw [← eLpNorm_congr_ae h.rep_ae]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall h.rep_bound)

theorem gradient_point (x : X) :
    classicalGradient (realRep u) x =
      Kernels.realRow E (rep (bandGradient N j _ (embedL2 u)) x) := by
  rw [← Localized.gradient_point h]
  apply PiLp.ext
  intro i
  rw [classicalGradient,realRep, fderiv_comp _ (realPart E).differentiable.differentiableAt
    ((Localized.rep_smooth h).differentiable (by simp) _),ContinuousLinearMap.fderiv]
  rfl

theorem gradient_ae :
    classicalGradient (realRep u) =ᵐ[volume] realBandGradient N j E u := by
  let v := bandGradient N j (Complexified E) (embedL2 u)
  have he : ⇑(realBandGradient N j E u) =ᵐ[volume] fun x => Kernels.realRow E (v x) :=
    (Kernels.realRow E).coeFn_compLpL v
  filter_upwards [he,(localized_bandGradient N j (embedL2 u)).rep_ae] with x hx h'
  rw [hx,h.gradient_point,h']

theorem gradient_bound :
    eLpNorm (classicalGradient (realRep u)) 2 volume ≤
      ENNReal.ofReal (kernelConstant N * scale j * ‖u‖) := by
  rw [eLpNorm_congr_ae h.gradient_ae,← Lp.enorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    ((realBandGradient N j E).le_of_opNorm_le (norm_realBandGradient N j E) u)

end RealLocalized
end Curvature.Sharp
