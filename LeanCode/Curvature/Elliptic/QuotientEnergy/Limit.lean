import Curvature.Elliptic.QuotientEnergy.Estimate
import Curvature.Measure.TestConvolution
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak derivatives from uniform difference bounds

A bounded family in a Hilbert space has a weak cluster point by
Banach–Alaoglu and the Riesz isometry. The action of each difference
quotient on a compactly supported test has a unique limit. This gives
an L² derivative without selecting pointwise values of an L² limit.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

namespace Curvature.Elliptic.QuotientEnergy

open Sobolev DifferenceQuotient

theorem weak_cluster {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : ℝ → E} {C : ℝ} (hb : ∀ t > 0, ‖u t‖ ≤ C) :
    ∃ v : E, ∀ w : E, ∀ a : ℝ, Tendsto (fun t => ⟪u t,w⟫) (𝓝[>] 0) (𝓝 a) →
      ⟪v,w⟫ = a := by
  let R := InnerProductSpace.toDual ℝ E
  let F : ℝ → WeakDual ℝ E := fun t => StrongDual.toWeakDual (R (u t))
  have hm : ∀ᶠ t in 𝓝[>] 0, F t ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) C := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change R (u t) ∈ closedBall (0 : StrongDual ℝ E) C
    rw [mem_closedBall, dist_zero_right, R.norm_map]
    exact hb t ht
  obtain ⟨L, _, hL⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) C).exists_mapClusterPt_of_frequently
    hm.frequently
  refine ⟨R.symm (WeakDual.toStrongDual L), fun w a ha => ?_⟩
  have he : ⟪R.symm (WeakDual.toStrongDual L),w⟫ = L w :=
    DFunLike.congr_fun (R.apply_symm_apply _) w
  rw [he]
  have hc : Continuous (fun l : WeakDual ℝ E => l w) := WeakDual.eval_continuous _
  have hcl := MapClusterPt.continuousAt_comp (f := fun l : WeakDual ℝ E => l w) hc.continuousAt hL
  have hh : ClusterPt (L w) (𝓝 a) := ClusterPt.mono hcl ha
  exact eq_of_nhds_neBot hh

def shift {E : Type*} (y : Point) (f : Field E) (x : Point) := f (x+y)

theorem shift_mem {E : Type*} [NormedAddCommGroup E] {f : Field E} {p : ℝ≥0∞}
    (hf : MemLp f p volume) (y : Point) : MemLp (shift y f) p volume :=
  hf.comp_measurePreserving (measurePreserving_add_right volume y)

theorem shift_norm {E : Type*} [NormedAddCommGroup E] {f : Field E}
    (hf : MemLp f 2 volume) (y : Point) : n₂ (shift y f) = n₂ f := by
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.1
    (measurePreserving_add_right volume y))

def testShift (f : Field ℝ) (φ : Test ⊤) (y : Point) := ∫ x, φ x * f (x+y)

theorem testShift_smooth {f : Field ℝ} (hf : MemLp f 2 volume) (φ : Test ⊤) (k : Index) :
    ContDiff ℝ (∞ : ℕ∞ω) (testShift f φ) ∧ ∀ y, fderiv ℝ (testShift f φ) y (axis k) =
      -(∫ x, testD [axis k] φ x * f (x+y)) := by
  let ψ := fun x : Point => φ (-x)
  have hc : ContDiff ℝ (∞ : ℕ∞ω) ψ := φ.contDiff.comp contDiff_neg
  have hk : HasCompactSupport ψ := φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg Point)
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have he : testShift f φ = fun y => ∫ x, B (f x) (ψ (y-x)) := by
    funext y
    change _ = ∫ x, φ (-(y-x)) * f x
    rw [← integral_add_right_eq_self (fun x => φ (-(y-x)) * f x) y]
    simp [testShift]
  obtain ⟨_, hs, hd⟩ := test_convolution B (hf.locallyIntegrable (by norm_num)) hc hk
  rw [he]
  refine ⟨hs, fun y => ?_⟩
  have hψ : directional [axis k] ψ = fun x => -testD [axis k] φ (-x) := by
    rw [← directional_testD]
    simpa only [neg_one_smul, zero_add, List.length_singleton, pow_one, neg_one_mul]
      using! directional_affine φ.contDiff [axis k] 0 (-1)
  apply (hd [axis k] y).2.trans
  rw [← integral_add_right_eq_self (fun x => B (f x) (directional [axis k] ψ (y-x))) y]
  change (∫ x, directional [axis k] ψ (y-(x+y)) * f (x+y)) = _
  simp [hψ, integral_neg]

theorem partial_of_shift_bound {f : Field ℝ} (hf : MemLp f 2 volume) (k : Index)
    {C : ℝ} (hb : ∀ t > 0, n₂ (shift (t • axis k) f - f) ≤ C * t) :
    ∃ g : Field ℝ, MemLp g 2 volume ∧ Partial ⊤ k f g := by
  let g (t : ℝ) := shift (t • axis k) f - f
  have hm (t : ℝ) : MemLp (g t) 2 volume := (shift_mem hf _).sub hf
  let u (t : ℝ) : L2Field ℝ := t⁻¹ • (hm t).toLp _
  have hu (t : ℝ) (ht : 0 < t) : ‖u t‖ ≤ C := by
    unfold u
    rw [norm_smul, Lp.norm_toLp, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      inv_mul_le_iff₀ ht, mul_comm t]
    exact hb t ht
  obtain ⟨v, hv⟩ := weak_cluster hu
  refine ⟨v, Lp.memLp v, ⟨(hf.locallyIntegrable (by norm_num)).locallyIntegrableOn _,
    ((Lp.memLp v).locallyIntegrable (by norm_num)).locallyIntegrableOn _, fun φ => ?_⟩⟩
  have hp : MemLp φ 2 volume := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  let w := hp.toLp _
  obtain ⟨hs, hd⟩ := testShift_smooth hf φ k
  have ht := ((hs.differentiable (by simp) 0).hasFDerivAt.hasLineDerivAt
    (axis k)).tendsto_slope_zero_right
  have hh (t : ℝ) : ⟪u t,w⟫ = t⁻¹ • (testShift f φ (0 + t • axis k) - testShift f φ 0) := by
    unfold u
    rw [real_inner_smul_left, L2.inner_def, zero_add, testShift, testShift, ← integral_sub]
    · refine congrArg (t⁻¹ * ·) (integral_congr_ae ?_)
      filter_upwards [(hm t).coeFn_toLp, hp.coeFn_toLp] with x hx h'
      unfold g at hx
      rw [hx, show w x = φ x from h', Real.inner_apply, Pi.sub_apply, shift, add_zero]
      ring
    · exact hp.integrable_mul (shift_mem hf _)
    · simp only [add_zero]; exact hp.integrable_mul hf
  have hx := hv w _ (ht.congr fun t => (hh t).symm)
  rw [hd, L2.inner_def] at hx
  simp only [add_zero] at hx
  simp only [smul_eq_mul, List.length_singleton, pow_one, neg_one_mul]
  refine Eq.trans ?_ hx
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp] with x h'
  rw [show w x = φ x from h', Real.inner_apply, mul_comm]

end Curvature.Elliptic.QuotientEnergy
