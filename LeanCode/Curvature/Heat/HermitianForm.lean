import Curvature.Heat.HermitianForm.Parts
import Curvature.Heat.Resolvent

/-!
# Closed gradient forms for smooth metric bundles

Lemma 36.1 (`st:fm039-1:closed-gradient-form`). The closure of the
test graph is a Hilbert completion in the sum of the two squared
norms. Its first projection embeds that completion into the original
section space. The second projection gives the covariant derivative.
The associated self-adjoint operator on compact tests is minus the
trace of the induced connection Hessian.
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
local notation "G" => volumeGraph hg D hD h hc C e

omit [ContMDiffVectorBundle ∞ A P 𝓘(ℝ,E)] in
/-- The completed graph identifies the original test space with its
dense image, equipped with the exact gradient norm. -/
theorem completion :
    Function.Injective (G).lift ∧ DenseRange (G).lift ∧ CompleteSpace (G).Domain ∧
    ∀ s, ‖(G).lift s‖ ^ 2 = ‖(G).val s‖ ^ 2 + ‖(G).grad s‖ ^ 2 :=
  ⟨(G).lift_injective (test_injective hg D hD h hc C e),(G).test_dense,
    inferInstance,(G).norm_sq_lift⟩

/-- The closed nonnegative connection form on the measured section space. -/
def closedForm : ClosedForm (C.Space μ) (G).Domain :=
  (G).form (test_dense hg D hD h hc C e) (iota_injective hg D hD hm h hc C e)

theorem closedForm_energy (u v : (G).Domain) :
    (closedForm hg D hD hm h hc C e).q u v =
      ⟪(G).gradient v,(G).gradient u⟫_ℂ := by
  rw [closedForm,TestGraph.form_q]
  rfl

theorem test_energy (s t : h.tests) :
    letI : RiemannianBundle T := hg.tangentMetric
    (closedForm hg D hD hm h hc C e).q ((G).lift s) ((G).lift t) =
      ∫ x, formPair (tangentFrame hg) (D s.val) (D t.val) x ∂μ := by
  letI : RiemannianBundle T := hg.tangentMetric
  letI := tangentSmooth hg
  letI : IsLocallyFiniteMeasure μ := (hg.toSmoothMetric.volumeMeasure_properties e).1
  let U := tangentFrame hg
  rw [closedForm_energy]
  exact (C.formClassOf_pairing U
    (formTest_mem I C U μ (derivativeTest hg D hD h s))
    (formTest_mem I C U μ (derivativeTest hg D hD h t))).2

/-- Both derivatives here are evaluated in the smooth bundles before
the result is taken as a section class. -/
def negativeTrace (s : h.tests) : h.tests :=
  letI : RiemannianBundle T := hg.tangentMetric
  adjointTest hg D hD h (derivativeTest hg D hD h s)

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ A]
  [ContMDiffVectorBundle ∞ A P 𝓘(ℝ,E)] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ A P] in
theorem negativeTrace_eq (s : h.tests) (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ (TangentSpace I x)} (hb : Observer.OrthoFrame (g x).toBilinForm b) :
    letI : RiemannianBundle T := hg.tangentMetric
    let z := derivativeTest hg D hD h s
    (negativeTrace hg D hD h s).val x =
      -∑ i, Current.baseDifferential hg.toSmoothMetric D z.val
        (z.property.1.mdifferentiable (by simp) x) (b i) (b i) := by
  letI : RiemannianBundle T := hg.tangentMetric
  exact Parts.adjoint_eq_trace hg D (derivativeTest hg D hD h s).property.1 hb

theorem generator_test (s : h.tests) :
    let F := closedForm hg D hD hm h hc C e
    ∃ hs : (G).val s ∈ F.generator.domain,
      F.generator ⟨(G).val s,hs⟩ = (G).val (negativeTrace hg D hD h s) := by
  letI : RiemannianBundle T := hg.tangentMetric
  exact ((G).differential_generator (test_dense hg D hD h hc C e)
    (iota_injective hg D hD hm h hc C e) s ((G).val (negativeTrace hg D hD h s))
    (fun t => test_parts hg D hD hm h hc C e t (derivativeTest hg D hD h s))).1

end Curvature.Heat.Hermitian
