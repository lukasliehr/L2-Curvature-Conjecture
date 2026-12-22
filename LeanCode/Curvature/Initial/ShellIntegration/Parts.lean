import Curvature.Initial.ShellIntegration.Divergence
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# One integration by parts on the high shell

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). After
differentiation under the frequency integral, move one derivative
onto a compact test. The complex pairing is linear in the first
entry. The conjugation in the second entry is real-linear.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real InnerProductSpace ContDiff Topology Manifold ComplexConjugate
noncomputable section

namespace Curvature.Initial.ShellIntegration
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport Phase A1 Width Fine Partitions extended pair)
open Inversion (Seed Sign Amplitude p)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Differentiate (unit unit_apply normalization partialX)
open ScalarSigns (timesRadius timesRadius_ae)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


open Sobolev (axis)

theorem compact_pair {u v : Space → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hk : HasCompactSupport v) : Integrable (fun x => ⟪v x,u x⟫_ℂ) volume :=
  (hv.inner hu).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hk fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_left])

theorem shift {u v : Space → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hk : HasCompactSupport v) (i : Fin 3) :
    pair u (fun x => fderiv ℝ v x (axis i)) =
      -pair (fun x => fderiv ℝ u x (axis i)) v := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).flip.comp Complex.conjCLE.toContinuousLinearMap
  have hc := (hu.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := axis i))
  have hd := (hv.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := axis i))
  have he := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := volume) (B := B) (v := axis i) (f := v) (g := u)
    (compact_pair hu.continuous hd (hk.fderiv_apply ℝ (axis i)))
    (compact_pair hc hv.continuous hk) (compact_pair hu.continuous hv.continuous hk)
    (fun x _ => hv.differentiable one_ne_zero x)
    (fun x _ => hu.differentiable one_ne_zero x)
  exact (neg_neg _).symm.trans (congrArg Neg.neg he.symm)

namespace Data

variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {σ : Sign}
    {b : Amplitude} {A V Λ : ℝ} {h : Width} {C : ℝ} (H : Data a σ b A V Λ)

variable {v : Space → ℂ} (hv : ContDiff ℝ 1 v) (hk : HasCompactSupport v)
include H hv hk

theorem identity {f : D} (hf : Shell Λ f) :
    pair (a.T σ H.bounded (timesRadius f)) v =
      Complex.I * (∑ i, pair (a.T σ (H.flux_bound i) f) (fun x => fderiv ℝ v x (axis i))) +
      Complex.I * pair (a.T σ H.div_bound f) v := by
  let F (i : Fin 3) := a.T σ (H.flux_bound i) f
  let G (i : Fin 3) (x : Space) := fderiv ℝ (F i) x (axis i)
  have hc (i) : Continuous (G i) :=
    ((H.flux_regular i f).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht := (operator_smooth a σ H.bounded H.smooth (timesRadius f)).continuous
  have he : ∑ i, pair (G i) v =
      Complex.I * pair (a.T σ H.bounded (timesRadius f)) v + pair (a.T σ H.div_bound f) v := by
    simp only [pair]
    rw [← integral_finsetSum _ (fun i _ => compact_pair (hc i) hv.continuous hk),
      ← integral_const_mul,← integral_add
        ((compact_pair ht hv.continuous hk).const_mul Complex.I)
        (compact_pair (H.div_continuous f) hv.continuous hk)]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    have hs : ∑ i, G i x = Complex.I * a.T σ H.bounded (timesRadius f) x +
        a.T σ H.div_bound f x := H.divergence_identity hf x
    dsimp only
    rw [← inner_sum,hs,inner_add_right,← smul_eq_mul,inner_smul_right]
  have hi (i) : pair (a.T σ (H.flux_bound i) f) (fun x => fderiv ℝ v x (axis i)) =
      -pair (G i) v := shift (H.flux_regular i f) hv hk i
  simp_rw [hi]
  rw [Finset.sum_neg_distrib,he,mul_neg,mul_add,← mul_assoc,Complex.I_mul_I,neg_one_mul]
  ring

end Data
end Curvature.Initial.ShellIntegration
