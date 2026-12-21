import Curvature.Hilbert.NFTensorBounds.Scalar
import Curvature.Hilbert.LevelBound
import Curvature.Geometry.OpenVolume

/-!
# Strict levels of a globally smooth scalar

For Lemma 6.25, the derivative of the positive part is controlled on
the strict superlevel, including when a level has positive measure.
Hölder on this set supplies the one-third power in Lemma 6.24.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

namespace NFTensorBounds
open ManifoldEnergy (SobolevBound tests d frame smooth chain_tests)
open Green.LapseEnergy (norm_d test_mem)
open Green.Acceleration (length_eq)
open EndProfile (speed standard standard_profile)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    {n : ℕ} {R₀ Λ S : ℝ} (A : ControlledEnds hg n R₀ Λ)
    (hS : SobolevBound hg S)
    {f G : M → ℝ} {b : ℝ}

open smoothPositivePart (deriv_range deriv_zero bounds)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
theorem truncation_diff (hg : IsRiemannian I g) (hf : ContMDiff I ℝ₀ ∞ f)
    (hd : ∀ x, hg.differentialNorm f x ≤ G x) {ε : ℝ} (he : 0 < ε) (x : M) :
    hg.differentialNorm (smoothPositivePart b ε ∘ f) x ≤ {q | b < f q}.indicator G x := by
  let ψ := smoothPositivePart b ε
  have hh (v : TangentSpace I x) : mvfderiv I (ψ ∘ f) x v =
      deriv ψ (f x) * mvfderiv I f x v :=
    Green.LogLapse.real_deriv hf x (((smoothPositivePart.smooth b ε).differentiable
      (by simp) _).hasDerivAt) v
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  have hψ := deriv_range b ε (f x)
  have heq : hg.differentialNorm (ψ ∘ f) x = deriv ψ (f x) * hg.differentialNorm f x := by
    apply (sq_eq_sq₀ (hg.differentialNorm_nonneg _ _) (mul_nonneg hψ.1
      (hg.differentialNorm_nonneg _ _))).mp
    rw [mul_pow,DivCurl.differentialNorm_sq hg _ e,DivCurl.differentialNorm_sq hg _ e,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change mvfderiv I (ψ ∘ f) x (e.val i) ^ 2 = deriv ψ (f x) ^ 2 *
      mvfderiv I f x (e.val i) ^ 2
    rw [hh,mul_pow]
  rw [heq]
  by_cases hx : b < f x
  · rw [indicator_of_mem (show x ∈ {q | b < f q} from hx)]
    exact (mul_le_of_le_one_left (hg.differentialNorm_nonneg _ _) hψ.2).trans (hd x)
  rw [indicator_of_notMem (show x ∉ {q | b < f q} from hx),show deriv ψ (f x) = 0 from
    deriv_zero he (le_of_not_gt hx),zero_mul]

include A hS in
theorem truncation_six (hf : ContMDiff I ℝ₀ ∞ f) (hn : ∀ x, 0 ≤ f x)
    (hm : MemLp f 2 (volumeMeasure hg)) (hG : MemLp G 2 (volumeMeasure hg))
    (hd : ∀ x, hg.differentialNorm f x ≤ G x) (hb : 0 < b) :
    eLpNorm (fun x => max (f x-b) 0) 6 (volumeMeasure hg) ≤ ENNReal.ofReal S *
      eLpNorm ({q | b < f q}.indicator G) 2 (volumeMeasure hg) := by
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have he (j) : 0 < ε j := by unfold ε; positivity
  let F (j : ℕ) := smoothPositivePart b (ε j) ∘ f
  have hs (j) : ContMDiff I ℝ₀ ∞ (F j) :=
    (smoothPositivePart.smooth _ _).contMDiff.comp hf
  have ha (j x) := bounds (he j) b (f x)
  have hv (j x) : 0 ≤ F j x := (ha j x).1
  have hi (j) : MemLp (F j) 2 (volumeMeasure hg) := by
    refine hm.mono' (hs j).continuous.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hv _ _)]
    exact (ha _ _).2.1.trans (max_le (sub_le_self _ hb.le) (hn x))
  have hl (x) : Tendsto (fun j => F j x) atTop (𝓝 (max (f x-b) 0)) := by
    have hh := (tendsto_const_nhds (x := max (f x-b) 0)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
      (fun j => sub_le_comm.mp (ha j x).2.2) (fun j => (ha j x).2.1)
  have hE : MeasurableSet {q | b < f q} := measurableSet_lt measurable_const hf.continuous.measurable
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun j => (hs j).continuous.aestronglyMeasurable) _ (.of_forall hl)).trans
      (liminf_le_of_frequently_le (Eventually.of_forall fun j => ?_).frequently)
  exact scalar_cutoff A hS standard_profile (hs j) (hv j) (hi j) (hG.indicator hE)
    (truncation_diff hg hf hd (he j))

theorem restricted_two {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {V : Set Y}
    (hv : MeasurableSet V) {u : Y → ℝ} (hu : MemLp u 6 μ) :
    eLpNorm (V.indicator u) 2 μ ≤ eLpNorm u 6 μ * μ V ^ (1/3:ℝ) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hv]
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2:ℝ≥0∞) ≤ 6)
    (hu.restrict V).1
  rw [Measure.restrict_apply_univ,show 1 / (2:ℝ≥0∞).toReal - 1 / (6:ℝ≥0∞).toReal =
    1/3 by norm_num] at hh
  exact hh.trans (mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _)

include A hS in
theorem pointwise (hf : ContMDiff I ℝ₀ ∞ f) (hn : ∀ x, 0 ≤ f x)
    (hm : MemLp f 2 (volumeMeasure hg)) (hG : MemLp G 2 (volumeMeasure hg))
    (hd : ∀ x, hg.differentialNorm f x ≤ G x) (hG₆ : MemLp G 6 (volumeMeasure hg))
    (x : M) :
    f x ≤ (eLpNorm f 6 (volumeMeasure hg)).toReal +
      4*S*(eLpNorm G 6 (volumeMeasure hg)).toReal := by
  let μ := volumeMeasure hg
  letI : μ.IsOpenPosMeasure := (hg.open_volume (EuclideanSpace.basisFun (Fin 3) ℝ)).2
  have h₆ : MemLp f 6 μ := ⟨hf.continuous.aestronglyMeasurable,
    (scalar_cutoff A hS standard_profile hf hn hm hG hd).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.2)⟩
  let K := S * (eLpNorm G 6 μ).toReal
  let D := (eLpNorm f 6 μ).toReal
  have hK : 0 ≤ K := mul_nonneg hS.1 ENNReal.toReal_nonneg
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have ht (t : ℝ) (hp : 0 < t) :
      (eLpNorm (fun z => max (f z-t) 0) 6 μ).toReal ≤ K * μ.real {z | t < f z} ^ (1/3:ℝ) := by
    have hu := (sixth_level hf.continuous.measurable h₆ hp).1
    have he := (truncation_six A hS hf hn hm hG hd hp).trans
      (mul_le_mul_right (restricted_two (measurableSet_lt measurable_const
        hf.continuous.measurable) hG₆) _)
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hG₆.2.ne (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hu.ne).ne)) he
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hS.1,ENNReal.toReal_mul,← ENNReal.toReal_rpow,
      ← mul_assoc] at hh
    exact hh
  refine (level_bound hf.continuous hn h₆ hK hD le_rfl ht).2 x |>.trans ?_
  change 4 * √(K*D) ≤ D + 4*S*(eLpNorm G 6 μ).toReal
  rw [mul_assoc (4:ℝ) S]
  change 4 * √(K*D) ≤ D + 4*K
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hK hD)]
  nlinarith [sq_nonneg (D-4*K)]

end NFTensorBounds
end Curvature.Hilbert
