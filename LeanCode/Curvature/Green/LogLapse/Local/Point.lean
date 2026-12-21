import Curvature.Green.LogLapse.Cost
import Curvature.Green.LogLapse.Local.Weighted
import Curvature.Green.LogLapse.Testing

/-!
# Testing the cutoff regularization against the Green inverse

For `st:global-maximal:lapse-W2`, bound the two nonlinear terms by the
weighted lengths, the Ricci term by the weighted logarithmic gradient
and the two cutoff errors by the unweighted inverse. All integrals
are on the open chart region with its induced Borel volume.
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

include hb

theorem inverse_test_bound (s : Source (restrict_riemannian hg U)) (hs : UnitSource s) :
    -(∫ x, (inverse L.sobolev s).value x *
      laplacian (restrict_riemannian hg U) ((b * u hg w) ∘ Subtype.val) x ∂ν) ≤ testCost A C := by
  let G : U → ℝ := (inverse L.sobolev s).value
  have hG : AEStronglyMeasurable G ν := Lp.aestronglyMeasurable _
  have hz : AEStronglyMeasurable (fun x : U => G x * (b x.val * z hg w x.val)) ν :=
    hG.mul ((hb.smooth.continuous.mul (continuous_z hg L.point.smooth_w)).comp
      continuous_subtype_val).aestronglyMeasurable
  have hk : AEStronglyMeasurable (fun x : U => G x * (b x.val * K hg k x.val)) ν :=
    hG.mul ((hb.smooth.continuous.mul (continuous_K hg L.input.regular)).comp
      continuous_subtype_val).aestronglyMeasurable
  have hP : AEStronglyMeasurable (P hg w ∘ Subtype.val) ν :=
    ((continuous_P hg L.point.smooth_w).comp continuous_subtype_val).aestronglyMeasurable
  have hA := L.input.nonneg
  have hC := L.sobolev.1
  have hB := energyCost_nonneg A C
  have hZ := weightCost_nonneg hC hC
    (show 0 ≤ secondNormCost C (energyCost A C) from Real.sqrt_nonneg _) hB
  have hK := weightCost_nonneg hC hC (show 0 ≤ secondNormCost C A from Real.sqrt_nonneg _) hA
  have h₁ := IntegralBound.product hz hP hZ hB (L.weight_z hb hs) L.P_two
  have h₂ := IntegralBound.product hk
    ((continuous_dK hg L.input.regular).comp continuous_subtype_val).aestronglyMeasurable
    hK hA (L.weight_K hb hs) L.dK_two
  have h₃ := IntegralBound.product hz
    ((continuous_R hg).comp continuous_subtype_val).aestronglyMeasurable
    hZ hA (L.weight_z hb hs) L.R_two
  have h₄ := IntegralBound.product hG hP (massCost_nonneg hC) hB (L.inverse_two hs) L.P_two
  have h₅ := IntegralBound.product hG
    (L.point.smooth_u.continuous.comp continuous_subtype_val).aestronglyMeasurable
    (massCost_nonneg hC) (Real.sqrt_nonneg _) (L.inverse_two hs) L.u_two
  have htwo : (0:ℝ) ≤ 2 := by norm_num
  have hr := ((((h₁.scale htwo).add (h₂.scale htwo)).add h₃).add
    (h₄.scale (mul_nonneg htwo hC))).add (h₅.scale hC)
  have ht := hb.smooth.mul L.point.smooth_u
  have hc := (compact_restrict U hb.compact hb.support).mul_right
    (f' := u hg w ∘ (Subtype.val : U → M))
  have hi := (green_test L.sobolev s (smooth_restrict U ht) hc).2.1
  rw [← integral_neg]
  refine (integral_mono_ae hi.neg hr.integrable ?_).trans hr.bound
  filter_upwards [inverse_nonneg L.sobolev hs.nonnegative] with x hx
  change -(G x * laplacian (restrict_riemannian hg U) ((b * u hg w) ∘ Subtype.val) x) ≤
    2 * (G x * (b x.val * z hg w x.val) * P hg w x.val) +
    2 * (G x * (b x.val * K hg k x.val) * dK hg k x.val) +
    G x * (b x.val * z hg w x.val) * R hg x.val +
    2 * C * (G x * P hg w x.val) + C * (G x * u hg w x.val)
  rw [laplace_restrict U hg ht,← mul_neg]
  refine (mul_le_mul_of_nonneg_left (L.test_laplace hb x.val) (show 0 ≤ G x from hx)).trans_eq ?_
  ring

include L in
theorem center_bound {p : M} (hp : p ∈ U) (hp' : p ∈ W) :
    z hg w p ≤ testCost A C := by
  letI : IsFiniteMeasure ν := ⟨L.finite.trans_lt ENNReal.ofReal_lt_top⟩
  have hc := (compact_restrict U hb.compact hb.support).mul_right
    (f' := u hg w ∘ (Subtype.val : U → M))
  have he := green_pointwise L.sobolev (smooth_restrict U (hb.smooth.mul L.point.smooth_u))
    hc (L.inverse_test_bound hb) ⟨p,hp⟩
  change b p * u hg w p ≤ _ at he
  rw [hb.one p hp',one_mul] at he
  exact (u_bounds hg w p).2.1.trans he

end Curvature.Green.LogLapse.LocalBounds
