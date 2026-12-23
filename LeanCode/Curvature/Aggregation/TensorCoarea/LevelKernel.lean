import Curvature.Optical.PhaseSlab.Kernels
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Level measures of a measurable family of regular functions

Lemma `st:fm136-5:tensor-coarea`. Let the metrics `g_z` and the regular functions `u_z` depend on a
parameter, so that the volumes form an s-finite kernel and `u` is jointly measurable. The measures
`|∇u_z|⁻¹ dA` on the levels are limits of difference quotients of volumes between two levels, hence
they form an s-finite kernel in the parameter and the level. No regularity in the parameter is
needed.
-/

open Filter Set Module Manifold IsManifold MeasureTheory ProbabilityTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.TensorCoarea

open Coarea (RegularLevel)
open Optical.PhaseSlab (lift Bump measurable_lift exists_kernel level_limit level_continuous)

variable {Z X M : Type*} [MeasurableSpace Z] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {S : Set Z} {g : Z → BilinearField 𝓘(ℝ,X) M} {u : Z → M → ℝ}

open Classical in
/-- The measure `|∇u_z|⁻¹ dA` on the level `s`, zero for parameters outside `S`. -/
def levelMeasure (h : ∀ z ∈ S, RegularLevel (g z) univ (u z)) (q : Z × ℝ) : Measure M :=
  if hq : q.1 ∈ S then (h q.1 hq).slice q.2 else 0

omit [MeasurableSpace Z] in
theorem levelMeasure_eq (h : ∀ z ∈ S, RegularLevel (g z) univ (u z)) {z : Z} (hz : z ∈ S)
    (s : ℝ) : levelMeasure h (z,s) = (h z hz).slice s := dif_pos hz

omit [MeasurableSpace Z] in
theorem levelMeasure_outside (h : ∀ z ∈ S, RegularLevel (g z) univ (u z)) {z : Z} (hz : z ∉ S)
    (s : ℝ) : levelMeasure h (z,s) = 0 := dif_neg hz

variable [MeasurableSpace X] [BorelSpace X]

/-- The level measures form an s-finite kernel. -/
theorem exists_levelKernel (hS : MeasurableSet S) (h : ∀ z ∈ S, RegularLevel (g z) univ (u z))
    (κ : Kernel Z M) [IsSFiniteKernel κ]
    (hκ : ∀ z (hz : z ∈ S), κ z =
      (h z hz).metric.toSmoothMetric.volumeMeasure (stdOrthonormalBasis ℝ X))
    {f : Z × M → ℝ} (hf : Measurable f) (hu : ∀ z ∈ S, ∀ x, f (z,x) = u z x) :
    ∃ L : Kernel (Z × ℝ) M, IsSFiniteKernel L ∧ ∀ q, L q = levelMeasure h q := by
  refine exists_kernel (E := X) (fun x φ hφ => ?_) ?_
  · let χ := chartAt X x
    let A (n : ℕ) : Set ((Z × ℝ) × M) :=
      {r | r.1.2 < f (r.1.1,r.2) ∧ f (r.1.1,r.2) < r.1.2 + 1/((n:ℝ)+1)}
    have hf' : Measurable fun r : (Z × ℝ) × M => f (r.1.1,r.2) :=
      hf.comp (measurable_fst.fst.prodMk measurable_snd)
    have hA (n) : MeasurableSet (A n) :=
      (measurableSet_lt measurable_fst.snd hf').inter
        (measurableSet_lt hf' (measurable_fst.snd.add_const _))
    let I (n : ℕ) (q : Z × ℝ) : ℝ≥0∞ := ((n+1 : ℕ) : ℝ≥0∞) *
      ∫⁻ p, (A n).indicator (fun r => lift χ φ r.2) (q,p) ∂κ q.1
    have hI (n) : Measurable (I n) := by
      refine Measurable.const_mul ?_ _
      exact Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
        (((measurable_lift χ hφ.continuous).comp measurable_snd).indicator (hA n))
    let T : Set (Z × ℝ) := {q | q.1 ∈ S}
    have hT : MeasurableSet T := measurable_fst hS
    refine measurable_of_tendsto_metrizable (f := fun n => T.indicator (I n))
      (fun n => (hI n).indicator hT) (tendsto_pi_nhds.mpr ?_)
    rintro ⟨z,s⟩
    by_cases hz : z ∈ S
    · have hl := level_limit (stdOrthonormalBasis ℝ X) (h z hz) hφ s
      rw [← hκ z hz] at hl
      rw [levelMeasure_eq h hz]
      refine hl.congr fun n => ?_
      rw [indicator_of_mem (show (z,s) ∈ T from hz)]
      refine congrArg _ (lintegral_congr fun p => ?_)
      by_cases hp : p ∈ u z ⁻¹' Ioo s (s + 1/((n:ℝ)+1))
      · rw [indicator_of_mem hp,indicator_of_mem (show ((z,s),p) ∈ A n by
          change s < f (z,p) ∧ f (z,p) < s + 1/((n:ℝ)+1)
          rw [hu z hz p]
          exact hp)]
      · rw [indicator_of_notMem hp,indicator_of_notMem fun hq : ((z,s),p) ∈ A n => hp (by
          change s < f (z,p) ∧ f (z,p) < s + 1/((n:ℝ)+1) at hq
          rw [hu z hz p] at hq
          exact hq)]
    · rw [levelMeasure_outside h hz,lintegral_zero_measure]
      refine tendsto_const_nhds.congr fun n => ?_
      exact (indicator_of_notMem (show (z,s) ∉ T from hz) _).symm
  · rintro x φ hφ ⟨z,s⟩
    by_cases hz : z ∈ S
    · rw [levelMeasure_eq h hz]
      exact (level_continuous (h z hz) (by simpa using hφ)).2 s
    · rw [levelMeasure_outside h hz,lintegral_zero_measure]
      exact ENNReal.zero_lt_top

/-- Integrals over the levels are jointly measurable in the parameter and the level. -/
theorem levelMeasure_measurable (hS : MeasurableSet S)
    (h : ∀ z ∈ S, RegularLevel (g z) univ (u z)) (κ : Kernel Z M) [IsSFiniteKernel κ]
    (hκ : ∀ z (hz : z ∈ S), κ z =
      (h z hz).metric.toSmoothMetric.volumeMeasure (stdOrthonormalBasis ℝ X))
    {f : Z × M → ℝ} (hf : Measurable f) (hu : ∀ z ∈ S, ∀ x, f (z,x) = u z x)
    {w : Z × M → ℝ≥0∞} (hw : Measurable w) :
    Measurable fun q : Z × ℝ => ∫⁻ x, w (q.1,x) ∂levelMeasure h q := by
  obtain ⟨L,hL,he⟩ := exists_levelKernel hS h κ hκ hf hu
  simp only [← he]
  exact Measurable.lintegral_kernel_prod_right' (κ := L)
    (f := fun r : (Z × ℝ) × M => w (r.1.1,r.2))
    (hw.comp (measurable_fst.fst.prodMk measurable_snd))

end Curvature.Aggregation.TensorCoarea
