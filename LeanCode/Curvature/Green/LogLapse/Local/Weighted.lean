import Curvature.Green.LogLapse.Local.Bounds

/-!
# The two weighted lengths on the chart

Step 2 of `st:global-maximal:lapse-W2`. Restrict the scalar squares and
their differential bounds, first for the logarithmic gradient and then
for the second form. The same compact cutoff and inverse are used.
-/

open Filter MeasureTheory Set TopologicalSpace Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse.LocalBounds
open Harmonic (X volumeMeasure restrict_riemannian laplacian)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {k : Tensor.Field X M 0 2} {w b : M → ℝ} {U W : Opens M}
    {A C : ℝ} (L : LocalBounds hg k w U A C) (hb : Cutoff hg W U C b)

local notation "ν" => volumeMeasure (restrict_riemannian hg U)

variable {s : Source (restrict_riemannian hg U)} (hs : UnitSource s)
include hb hs

theorem weight_z :
    eLpNorm (fun x : U => (inverse L.sobolev s).value x * (b x.val * z hg w x.val)) 2 ν ≤
      ENNReal.ofReal (weightCost C C (secondNormCost C (energyCost A C)) (energyCost A C)) := by
  refine weight_bound L.sobolev hs (smooth_restrict U hb.smooth)
    (compact_restrict U hb.compact hb.support) (fun x => hb.bounds x.val)
    (fun x => (norm_restrict U hg hb.smooth x).trans_le (hb.deriv _))
    ((continuous_z hg L.point.smooth_w).comp continuous_subtype_val).measurable
    (fun x => hg.differentialNorm_nonneg w x.val) (fun _ => Real.sqrt_nonneg _)
    (smooth_restrict U L.point.smooth_f) (fun x => L.point.sq x.val)
    (fun x => (norm_restrict U hg L.point.smooth_f x).trans_le (L.point.df _))
    L.sobolev.1 (Real.sqrt_nonneg _) (energyCost_nonneg _ _)
    ((continuous_P hg L.point.smooth_w).comp continuous_subtype_val).measurable L.z_two L.P_two

theorem weight_K :
    eLpNorm (fun x : U => (inverse L.sobolev s).value x * (b x.val * K hg k x.val)) 2 ν ≤
      ENNReal.ofReal (weightCost C C (secondNormCost C A) A) := by
  refine weight_bound L.sobolev hs (smooth_restrict U hb.smooth)
    (compact_restrict U hb.compact hb.support) (fun x => hb.bounds x.val)
    (fun x => (norm_restrict U hg hb.smooth x).trans_le (hb.deriv _))
    ((continuous_K hg L.input.regular).comp continuous_subtype_val).measurable
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (smooth_restrict U L.point.smooth_V) (fun _ => rfl)
    (fun x => (norm_restrict U hg L.point.smooth_V x).trans_le (L.point.dV _))
    L.sobolev.1 (Real.sqrt_nonneg _) L.input.nonneg
    ((continuous_dK hg L.input.regular).comp continuous_subtype_val).measurable L.K_two L.dK_two

omit hs [T2Space M] in
include L in
theorem test_laplace (x : M) :
    -laplacian hg (b * u hg w) x ≤
      2 * (b x * z hg w x) * P hg w x + 2 * (b x * K hg k x) * dK hg k x +
      (b x * z hg w x) * R hg x + 2 * C * P hg w x + C * u hg w x := by
  have ht := neg_le_of_abs_le ((gradient_pair_le hg b (u hg w) x).trans
    (mul_le_mul (hb.deriv x) (L.point.du x)
      (hg.differentialNorm_nonneg _ _) L.sobolev.1))
  have he := mul_le_mul_of_nonneg_left (L.point.upper x) (hb.bounds x).1
  have hu := mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hb.laplace x))
    (zero_le_one.trans (u_bounds hg w x).1)
  rw [laplacian_mul hg hb.smooth L.point.smooth_u]
  linarith only [ht,he,hu]

end Curvature.Green.LogLapse.LocalBounds
