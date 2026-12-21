import Curvature.Sharp.Kernels.Real
import Curvature.Sobolev.RealSobolev

/-!
# Exact real restriction of the gradient multiplier

Equality of the two continuous representatives holds everywhere,
so differentiating it identifies the complexified gradient with
the complex multiplier on the band.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class Gradient Hs axis classicalGradient kernel)
variable {N j : ℕ} {E : Type*} [NormedAddCommGroup E]
open Sobolev (Complexified embedL2 embedGradient embedGradientL2)
open Sobolev.Complexified (embed)

namespace RealLocalized

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u : L2Class 2 E}
    (h : RealLocalized N j u)
include h

theorem embed_rep : embed ∘ realRep u = rep (embedL2 u) := by
  apply (Continuous.ae_eq_iff_eq volume (embed.continuous.comp h.rep_smooth.continuous)
    (Localized.rep_smooth h).continuous).mp
  filter_upwards [h.rep_ae,Localized.rep_ae h,Sobolev.embedL2_ae u] with x hr hc he
  rw [Function.comp_apply,hr,hc,he]

theorem embed_gradient (x : X) :
    embedGradient (classicalGradient (realRep u) x) =
      classicalGradient (rep (embedL2 u)) x := by
  rw [← h.embed_rep]
  apply PiLp.ext
  intro i
  change embed.toContinuousLinearMap (fderiv ℝ (realRep u) x (axis i)) =
    fderiv ℝ (embed.toContinuousLinearMap ∘ realRep u) x (axis i)
  rw [fderiv_comp _ embed.toContinuousLinearMap.differentiable.differentiableAt
    (h.rep_smooth.differentiable (by simp) _),ContinuousLinearMap.fderiv]
  rfl

theorem embed_gradient_class :
    embedGradientL2 (realBandGradient N j E u) = bandGradient N j (Complexified E) (embedL2 u) := by
  apply Lp.ext
  filter_upwards [(Sobolev.memLp_embedGradient (realBandGradient N j E u)).coeFn_toLp,
    h.gradient_ae,Localized.gradient_ae h] with x hx hr hc
  rw [embedGradientL2,hx,← hr,← hc,h.embed_gradient]

end RealLocalized
end Curvature.Sharp
