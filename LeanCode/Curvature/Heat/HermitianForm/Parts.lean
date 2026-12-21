import Curvature.Heat.HermitianForm.Graph
import Curvature.Heat.HermitianParts
import Curvature.Measure.Coarea.FoliationChart.Volume

/-!
# Measured graph and smooth adjoint

Lemma 36.1 (`st:fm039-1:closed-gradient-form`). Read the geometric
integration by parts identity in the exact classes used by the
graph. Density of the form tests then implies closability of the
covariant derivative on compact tests.
-/

open Filter MeasureTheory Bundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold

noncomputable section

namespace Curvature.Heat.Hermitian

attribute [local instance] InnerProductSpace.complexToReal

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {P : M → Type*} [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℂ (P x)]
    [FiberBundle A P] [VectorBundle ℝ A P] [ContMDiffVectorBundle ∞ A P 𝓘(ℝ,E)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ A P]
    {g : BilinearField 𝓘(ℝ,E) M} (hg : IsRiemannian 𝓘(ℝ,E) g)
    (D : CovariantDerivative 𝓘(ℝ,E) A P) (hD : Current.SmoothConnection D)
    (hm : D.IsMetricCompatible) (h : SmoothAction 𝓘(ℝ,E) A P) (hc : ComplexConnection D)
    {m : ℕ} (C : Coordinates A P m) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : OrthonormalBasis κ ℝ E)

local notation "I" => 𝓘(ℝ,E)
local notation "T" => (fun x : M => TangentSpace I x)
local notation "μ" => hg.toSmoothMetric.volumeMeasure e


/-- The Hilbert targets use the Riemannian volume on the whole base. -/
def volumeGraph : TestGraph h.tests (C.Space μ) (C.FormSpace (finrank ℝ E) μ) :=
  letI : IsLocallyFiniteMeasure μ := (hg.toSmoothMetric.volumeMeasure_properties e).1
  graph hg D hD h hc C μ

local notation "G" => volumeGraph hg D hD h hc C e

theorem test_dense : DenseRange (G).val := by
  letI : IsLocallyFiniteMeasure μ := (hg.toSmoothMetric.volumeMeasure_properties e).1
  exact h.test_dense C μ

omit [ContMDiffVectorBundle ∞ A P 𝓘(ℝ,E)] in
theorem test_injective : Function.Injective (G).val := by
  letI : IsLocallyFiniteMeasure μ := (hg.toSmoothMetric.volumeMeasure_properties e).1
  letI : (μ).IsOpenPosMeasure := ⟨fun _ ho hn => (Coarea.volume_open_pos e hg ho hn).ne'⟩
  exact h.test_injective μ C

include hm in
theorem test_parts :
    letI : RiemannianBundle T := hg.tangentMetric
    letI := tangentSmooth hg
    letI : IsLocallyFiniteMeasure μ := (hg.toSmoothMetric.volumeMeasure_properties e).1
    ∀ (s : h.tests) (z : formTests I E A T P),
      ⟪formTestClass I C (tangentFrame hg) μ z,(G).grad s⟫_ℂ =
        ⟪(G).val (adjointTest hg D hD h z),(G).val s⟫_ℂ := by
  letI : RiemannianBundle T := hg.tangentMetric
  letI := tangentSmooth hg
  letI : IsLocallyFiniteMeasure μ := (hg.toSmoothMetric.volumeMeasure_properties e).1
  intro s z
  let U := tangentFrame hg
  have H := Parts.integral hg D z.property.1 s.property.1 hD hm h hc (.inl s.property.2)
    e (fun x => (basis U x).toBasis) (tangent_ortho hg)
  simp only [OrthonormalBasis.coe_toBasis] at H
  exact (C.formClassOf_pairing U (formTest_mem I C U μ (derivativeTest hg D hD h s))
    (formTest_mem I C U μ z)).2.trans (H.trans
      (C.classOf_pairing (h.test_mem μ s) (h.test_mem μ (adjointTest hg D hD h z))).2.1.symm)

include hm in
theorem iota_injective : Function.Injective (G).iota := by
  letI : RiemannianBundle T := hg.tangentMetric
  letI := tangentSmooth hg
  letI : IsLocallyFiniteMeasure μ := (hg.toSmoothMetric.volumeMeasure_properties e).1
  exact (G).iota_injective (formTestClass I C (tangentFrame hg) μ)
    (fun z => (G).val (adjointTest hg D hD h z))
    (formTest_dense I C μ (tangentFrame hg)) (test_parts hg D hD hm h hc C e)

end Curvature.Heat.Hermitian
