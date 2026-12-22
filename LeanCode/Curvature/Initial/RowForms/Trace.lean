import Curvature.Initial.StructuredSymbol.Pair
import Curvature.Initial.SelectedCartesian.First
import Curvature.Initial.PacketSobolev.Partial

/-!
# Scalar version of the real graph trace inequality

For `st:fd084-1:field-norms`, identify a real scalar with a
one-entry Cartesian array by a linear isometry. The exact
integer identity transfers its Sobolev norm without a loss.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowForms
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Sobolev (classicalGradient Gradient axis)
open DiagonalCaps (H1real)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


variable (P : Pair) (w : Sphere) {f : Space → ℝ}

def single : ℝ →L[ℝ] EuclideanSpace ℝ Unit :=
  (OrthonormalBasis.singleton Unit ℝ).repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem single_norm (a : ℝ) : ‖single a‖ = ‖a‖ :=
  (OrthonormalBasis.singleton Unit ℝ).repr.norm_map a

theorem single_trace : P.G.traceSup w (single ∘ f) = P.G.traceSup w f := by
  refine iSup_congr fun s => eLpNorm_congr_norm_ae ?_
  exact .of_forall fun x => single_norm (f x.val)

theorem single_norm_eq (p : ℝ≥0∞) :
    eLpNorm (single ∘ f) p volume = eLpNorm f p volume :=
  eLpNorm_congr_norm_ae (.of_forall fun x => single_norm (f x))

theorem single_gradient (hf : ContDiff ℝ 1 f) (p : ℝ≥0∞) :
    eLpNorm (classicalGradient (single ∘ f)) p volume =
      eLpNorm (classicalGradient f) p volume := by
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq]
  simp only [classicalGradient,(single.hasFDerivAt.comp x
    (hf.differentiable one_ne_zero x).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,WithLp.ofLp_toLp,single_norm]

theorem single_h1 (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    H1real (single ∘ f) = H1real f := by
  have hh : ContDiff ℝ 1 (single ∘ f) := single.contDiff.comp hf
  have hu := hc.comp_left (g := single) (map_zero single)
  apply (ENNReal.pow_right_strictMono (by decide : (2:ℕ) ≠ 0)).injective
  change H1real (single ∘ f)^2 = H1real f^2
  rw [SelectedCartesian.first_energy hh (hh.continuous.memLp_of_hasCompactSupport hu)
    (Sobolev.classicalGradient_memLp hh hu _),
    SelectedCartesian.first_energy hf (hf.continuous.memLp_of_hasCompactSupport hc)
      (Sobolev.classicalGradient_memLp hf hc _),
    single_norm_eq,single_gradient hf]

theorem trace (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    P.G.traceSup w f ≤ ENNReal.ofReal P.Ctr * (eLpNorm f 2 volume) ^ (1/2:ℝ) *
      H1real f ^ (1/2:ℝ) := by
  have hh := P.g6.real (single ∘ f) (single.contDiff.comp hf) (hc.comp_left (map_zero single))
  have ht := (le_iSup (fun v => P.G.traceSup v (single ∘ f)) w).trans hh
  rwa [single_trace,single_norm_eq,single_h1 hf hc] at ht

theorem four (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    eLpNorm f 4 volume ≤ PacketSobolev.interpolation * H1real f :=
  PacketSobolev.one_four hf hc

end Curvature.Initial.RowForms
