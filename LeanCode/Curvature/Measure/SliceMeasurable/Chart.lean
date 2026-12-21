import Curvature.Measure.SliceMeasurable.Interval
import Curvature.Measure.ChartDensity
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integrating on a relative time chart

For `st:fm175-1:slice-measurable`, the total chart is a homeomorphism.
Only the charts of the individual fibres need derivatives. No choices
of total coordinate maps into an empty fibre are required.
-/

open Filter MeasureTheory Set Module TopologicalSpace
open scoped ENNReal Manifold Topology

noncomputable section

namespace Curvature.SliceMeasurable

variable {J : Time.Interval} {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The subspace topology and Borel sets on an actual level. -/
abbrev Fibre (t : M → J) (s : J) := ↥{x : M | t x = s}

variable {t : M → J} [∀ s, ChartedSpace E (Fibre t s)]
    {g : ∀ s, BilinearField 𝓘(ℝ,E) (Fibre t s)} {b : OrthonormalBasis ι ℝ E}

/-- A chart with its continuous spatial metric matrix. For a nonempty
fibre the restriction is given as a C¹ metric chart, which suffices for
the volume formula. -/
structure Patch (t : M → J) [∀ s, ChartedSpace E (Fibre t s)]
    (g : ∀ s, BilinearField 𝓘(ℝ,E) (Fibre t s)) (b : OrthonormalBasis ι ℝ E) where
  e : OpenPartialHomeomorph M (J × E)
  time : ∀ x ∈ e.source, (e x).1 = t x
  matrix : J × E → Matrix ι ι ℝ
  regular : ContinuousOn matrix e.target
  vertical : ∀ s, Nonempty (Fibre t s) →
    ∃ X : MetricCoordinates 𝓘(ℝ,E) (Fibre t s),
      X.source = {y | (s,y) ∈ e.target} ∧ X.target = Subtype.val ⁻¹' e.source ∧
      ∀ y ∈ X.source, (X.toFun y).val = e.symm (s,y) ∧
        matrix (s,y) = Chart.gram (X.form (g s) y) b.toBasis

namespace Patch

variable (C : Patch t g b) {u : M → ℝ}

def density (z : J × E) := Real.sqrt |(C.matrix z).det|

def integrand (u : M → ℝ) : J × E → ℝ≥0∞ :=
  C.e.target.indicator (fun z => ENNReal.ofReal (u (C.e.symm z) * C.density z))

theorem density_continuous : ContinuousOn C.density C.e.target :=
  (continuousOn_iff_continuous_restrict).mpr C.regular.restrict.matrix_det.abs.sqrt

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

theorem integrand_measurable (hu : Measurable u) : Measurable (C.integrand u) := by
  apply measurable_of_restrict_of_restrict_compl C.e.open_target.measurableSet
  · have he : C.e.target.restrict (C.integrand u) = fun z =>
        ENNReal.ofReal (u (C.e.symm z.val) * C.density z.val) :=
      funext fun z => by simp only [Set.restrict_apply,integrand,indicator_of_mem z.property]
    rw [he]
    exact ((hu.comp C.e.continuousOn_symm.restrict.measurable).mul
      C.density_continuous.restrict.measurable).ennreal_ofReal
  · have he : C.e.targetᶜ.restrict (C.integrand u) = fun _ => 0 :=
      funext fun z => by simp only [Set.restrict_apply,integrand,indicator_of_notMem z.property]
    rw [he]
    exact measurable_const

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- At the boundary of the chart the extended value is zero. -/
theorem integrand_lower (hu : Continuous u) (y : E) :
    LowerSemicontinuous (fun s => C.integrand u (s,y)) := by
  intro s
  by_cases hs : (s,y) ∈ C.e.target
  · have he := C.e.open_target.mem_nhds hs
    have hc : ContinuousAt (C.integrand u) (s,y) := by
      have hh := ENNReal.continuous_ofReal.continuousAt.comp
        ((hu.continuousAt.comp (C.e.continuousOn_symm.continuousAt he)).mul
          (C.density_continuous.continuousAt he))
      exact hh.congr (eventually_of_mem he fun _ hz => (indicator_of_mem hz _).symm)
    exact (hc.comp (f := fun t : J => (t,y))
      (continuous_id.prodMk continuous_const).continuousAt).lowerSemicontinuousAt
  · intro c h
    exact False.elim ((not_lt_of_ge (show 0 ≤ c from zero_le))
      ((indicator_of_notMem hs _ : C.integrand u (s,y) = 0) ▸ h))

def localIntegral (u : M → ℝ) (s : J) := ∫⁻ y : E, C.integrand u (s,y)

omit [MeasurableSpace M] [BorelSpace M] in
theorem local_lower (hu : Continuous u) : LowerSemicontinuous (C.localIntegral u) := by
  letI : MeasurableSpace M := borel _
  letI : BorelSpace M := ⟨rfl⟩
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro s
  exact (lintegral_mono fun y => (C.integrand_lower hu y).le_liminf s).trans
    (lintegral_liminf_le (fun _ => (C.integrand_measurable hu.measurable).comp
      (measurable_const.prodMk measurable_id)))

theorem local_measurable (hu : Measurable u) : Measurable (C.localIntegral u) :=
  (C.integrand_measurable hu).lintegral_prod_right'

variable [∀ s, IsManifold 𝓘(ℝ,E) 1 (Fibre t s)] [SecondCountableTopology M]

/-- Identification with the prescribed fibre volume, also on empty levels. -/
theorem local_eq (hg : ∀ s, SmoothMetric 𝓘(ℝ,E) (g s)) (hu : Measurable u)
    (hs : Function.support u ⊆ C.e.source) (s : J) :
    C.localIntegral u s = ∫⁻ x : Fibre t s, ENNReal.ofReal (u x.val)
      ∂(hg s).volumeMeasure b := by
  rcases isEmpty_or_nonempty (Fibre t s) with hem | hn
  · have he (y : E) : (s,y) ∉ C.e.target := by
      intro hy
      have ht := C.time _ (C.e.map_target hy)
      rw [C.e.right_inv hy] at ht
      exact hem.false ⟨C.e.symm (s,y),ht.symm⟩
    simp [localIntegral,integrand,he]
  obtain ⟨X,hX,hY,hc⟩ := C.vertical s hn
  have ht : Function.support (fun x : Fibre t s => ENNReal.ofReal (u x.val)) ⊆ X.target := by
    rw [hY]
    exact fun x hx => hs (show u x.val ≠ 0 from fun hz => hx (by simp [hz]))
  rw [(hg s).lintegral_volumeMeasure b X (f := fun x => ENNReal.ofReal (u x.val))
    (hu.comp measurable_subtype_coe).ennreal_ofReal ht,
    ← lintegral_indicator X.source_measurable]
  refine lintegral_congr fun y => ?_
  have he : y ∈ X.source ↔ (s,y) ∈ C.e.target := by rw [hX]; rfl
  by_cases hy : y ∈ X.source
  · simp only [integrand, indicator_of_mem hy, indicator_of_mem (he.mp hy), (hc y hy).1,
      density, (hc y hy).2, ENNReal.ofReal_mul' (Real.sqrt_nonneg _)]
    rfl
  · simp only [integrand, indicator_of_notMem hy, indicator_of_notMem (mt he.mpr hy)]

end Patch
end Curvature.SliceMeasurable
