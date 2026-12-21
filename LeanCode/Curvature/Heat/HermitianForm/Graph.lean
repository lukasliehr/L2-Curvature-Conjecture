import Curvature.Heat.HermitianDensity
import Curvature.Heat.HermitianParts.Adjoint
import Curvature.Heat.ClosedForm.Gradient
import Curvature.Geometry.Distance.Basic

/-!
# The test graph of a smooth Hermitian connection

Lemma 36.1 (`st:fm039-1:closed-gradient-form`). A single measurable
orthonormal frame reads the tangent slot of every derivative class.
The connection sends compact smooth sections to compact smooth
one-forms. Its complex scalar law gives a complex-linear graph.
-/

open Filter MeasureTheory Bundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Curvature.Heat.Hermitian

open Hilbert.Sections

attribute [local instance] InnerProductSpace.complexToReal

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} (hg : IsRiemannian 𝓘(ℝ,E) g)

local notation "I" => 𝓘(ℝ,E)
local notation "T" => (fun x : M => TangentSpace I x)

theorem tangentSmooth :
    letI : RiemannianBundle T := hg.tangentMetric
    IsContMDiffRiemannianBundle I ∞ E T :=
  letI : RiemannianBundle T := hg.tangentMetric
  ⟨hg.bundleMetric.inner,hg.bundleMetric.contMDiff,fun _ _ _ => rfl⟩

def tangentFrame [SecondCountableTopology M] :
    letI : RiemannianBundle T := hg.tangentMetric
    Frame E T (finrank ℝ E) :=
  letI : RiemannianBundle T := hg.tangentMetric
  letI := tangentSmooth hg
  Classical.choice (measurable_frame I (finBasis ℝ E))

theorem tangent_ortho [SecondCountableTopology M] (x : M) :
    letI : RiemannianBundle T := hg.tangentMetric
    Observer.OrthoFrame (g x).toBilinForm (basis (tangentFrame hg) x).toBasis := by
  letI : RiemannianBundle T := hg.tangentMetric
  let b := basis (tangentFrame hg) x
  have he (v w : TangentSpace I x) : g x v w = ⟪v,w⟫_ℝ := by
    rw [← hg.bundleMetric_inner]
    rfl
  intro i j
  change g x (b.toBasis i) (b.toBasis j) = _
  rw [OrthonormalBasis.coe_toBasis,he]
  exact orthonormal_iff_ite.mp b.orthonormal i j

variable [T2Space M] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {P : M → Type*} [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℂ (P x)]
    [FiberBundle A P] [VectorBundle ℝ A P]
    (D : CovariantDerivative 𝓘(ℝ,E) A P) (hD : Current.SmoothConnection D)
    (h : SmoothAction 𝓘(ℝ,E) A P)

def derivativeTest (s : h.tests) :
    letI : RiemannianBundle T := hg.tangentMetric
    formTests I E A T P := by
  letI : RiemannianBundle T := hg.tangentMetric
  refine ⟨D s.val,?_,?_⟩
  · apply contMDiffOn_univ.mp
    exact (hD univ isOpen_univ).contMDiff (σ := s.val) (by simpa using s.property.1.contMDiffOn)
  · obtain ⟨K,hK,hs⟩ := s.property.2
    refine ⟨K,hK,fun x hx => ?_⟩
    have he : ∀ᶠ y in 𝓝 x, s.val y = (0 : ∀ p, P p) y :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) hs
    exact (D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (s.property.1.mdifferentiable (by simp) x)
      (mdifferentiableAt_zeroSection ℝ P) univ_mem he).trans (congrFun D.zero x)

def adjointTest :
    letI : RiemannianBundle T := hg.tangentMetric
    formTests I E A T P → h.tests := by
  letI : RiemannianBundle T := hg.tangentMetric
  intro z
  exact ⟨Parts.adjoint hg D z.val z.property.1,Parts.adjoint_smooth hg D z.property.1 hD,
    Parts.adjoint_supported hg D z.property.1 z.property.2⟩

variable [FiniteDimensional ℝ A] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ A P]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (hc : ComplexConnection D) {m : ℕ} (C : Coordinates A P m)
    (μ : Measure M) [IsLocallyFiniteMeasure μ]

def differential : h.tests →ₗ[ℂ] C.FormSpace (finrank ℝ E) μ := by
  letI : RiemannianBundle T := hg.tangentMetric
  letI := tangentSmooth hg
  let U := tangentFrame hg
  have hm (s : h.tests) : MemForm A U μ (D s.val) :=
    formTest_mem I C U μ (derivativeTest hg D hD h s)
  refine ⟨⟨fun s => C.formClassOf U (hm s),?_⟩,?_⟩
  · intro s t
    have he : D (s+t).val = D s.val + D t.val := funext fun x =>
      D.isCovariantDerivativeOnUniv.add (s.property.1.mdifferentiable (by simp) x)
        (t.property.1.mdifferentiable (by simp) x)
    have ha : MemForm A U μ (D s.val + D t.val) := he ▸ hm (s + t)
    exact ((C.formClassOf_eq_iff U (hm (s+t)) ha).mpr (.of_forall fun x => congrFun he x)).trans
      (C.formClassOf_add U (hm s) (hm t) ha)
  · intro a s
    have he : D (a • s).val = a • D s.val := funext fun x =>
      ContinuousLinearMap.ext (hc a s.val s.property.1 x)
    have ha : MemForm A U μ (a • D s.val) := he ▸ hm (a • s)
    exact ((C.formClassOf_eq_iff U (hm (a • s)) ha).mpr (.of_forall fun x => congrFun he x)).trans
      (C.formClassOf_smul U a (hm s) ha)

def graph : TestGraph h.tests (C.Space μ) (C.FormSpace (finrank ℝ E) μ) :=
  ⟨h.testClass μ C,differential hg D hD h hc C μ⟩

theorem graph_gradient (s : h.tests) :
    letI : RiemannianBundle T := hg.tangentMetric
    letI := tangentSmooth hg
    (graph hg D hD h hc C μ).grad s =
      formTestClass I C (tangentFrame hg) μ (derivativeTest hg D hD h s) := rfl

end Curvature.Heat.Hermitian
