import Curvature.Measure.Coarea.Regular.Domain
import Curvature.Measure.Coarea.Regular.Euclidean

/-!
# Regular spatial coarea

Definition 30.13 (`st:coarea:level-setting`) and Theorem 30.14
(`sc:coarea:regular-level`). The weighted level measures integrate
to the restricted ambient volume. The nonnegative and complex
formulas on the open domain are `RegularLevel.coarea_domain` and
`RegularLevel.coarea_domain_complex`. The Euclidean specialization
uses the norm of the ordinary gradient in all dimensions at least two.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Coarea

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

namespace RegularLevel

variable {g : BilinearField 𝓘(ℝ,E) M} {U : Set M} {u : M → ℝ}
    (h : RegularLevel g U u)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem measurable_slice : Measurable h.slice := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  apply Measure.measurable_of_measurable_coe
  intro A hA
  convert (h.disintegrate (stdOrthonormalBasis ℝ E)
    (measurable_const.indicator hA : Measurable (A.indicator (1 : M → ℝ≥0∞)))).1 using 1
  exact funext fun _ => (lintegral_indicator_one hA).symm

theorem measure_eq [MeasurableSpace E] [BorelSpace E] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : OrthonormalBasis ι ℝ E) :
    (h.metric.volumeMeasure a).restrict U = volume.bind h.slice := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_bind h.measurable_slice.aemeasurable hf.aemeasurable]
  exact (h.disintegrate a hf).2

theorem exceptional_zero {f : M → ℂ} (hf : Measurable f) (s : ℝ)
    (hs : (∫⁻ p : level U u s, ‖f p.val‖ₑ * ENNReal.ofReal (h.lapse p.val) ∂h.area s) = ⊤) :
    (∫ p : level U u s, h.lapse p.val • f p.val ∂h.area s) = 0 := by
  have hn : s ∉ finiteSections h.slice f := by
    rw [finiteSections,mem_setOf,h.lintegral_slice s hf.enorm]
    exact not_lt.mpr hs.ge
  rw [← h.integral_slice s hf,← sectionIntegral_eq hf,sectionIntegral,indicator_of_notMem hn]

end RegularLevel
end Curvature.Coarea
