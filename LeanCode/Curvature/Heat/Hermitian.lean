import Curvature.Heat.HermitianForm
import Curvature.Heat.Hermitian.Complexification.Regularity

/-!
# Gradient forms on Hermitian bundles and complexifications

For `st:fm039-1:closed-gradient-form`, `Hermitian.closedForm` and
`Hermitian.generator_test` give the form and operator on a Hermitian
bundle. Here they are instantiated on the complexification of any
smooth real metric bundle. The rank may be zero. All real and
imaginary sections and their derivatives live in the original fibres.
-/

open Filter MeasureTheory Bundle FiberBundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold

noncomputable section

namespace Curvature.Heat.Hermitian.Complexification

open Sobolev Complexified Plane.Fibre

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle A V] [VectorBundle ℝ A V]

local notation "I" => 𝓘(ℝ,E)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Compact tests are exactly pairs of ordinary real compact smooth sections. -/
theorem test_iff [∀ x, FiniteDimensional ℝ (V x)] (s : ∀ x, Fibres V x) :
    s ∈ (smoothAction A V I).tests ↔
      (ContMDiff I ((I).prod 𝓘(ℝ,A)) ∞ (fun x => TotalSpace.mk' A x (re s x)) ∧ Supported (re s)) ∧
      (ContMDiff I ((I).prod 𝓘(ℝ,A)) ∞ (fun x => TotalSpace.mk' A x (im s x)) ∧ Supported (im s)) := by
  constructor
  · rintro ⟨hs,K,hK,h⟩
    obtain ⟨hr,hi⟩ := (smooth_iff A V I s).mp hs
    refine ⟨⟨hr,K,hK,fun x hx => ?_⟩,⟨hi,K,hK,fun x hx => ?_⟩⟩
    · rw [re,h x hx,map_zero]
    · rw [im,h x hx,imag_zero]
  · rintro ⟨⟨hr,K,hK,h⟩,⟨hi,L,hL,k⟩⟩
    refine ⟨(smooth_iff A V I s).mpr ⟨hr,hi⟩, K ∪ L, hK.union hL, fun x hx => ?_⟩
    change s x = 0
    have he : ofPair (re s x) (im s x) = s x := Plane.Fibre.assemble _
    rw [← he,h x (fun y => hx (.inl y)),k x (fun y => hx (.inr y)),zero_pair]

variable [FiniteDimensional ℝ A]

variable (A V) in
include A in
theorem fibreFinite (x : M) : FiniteDimensional ℝ (V x) :=
  (VectorBundle.continuousLinearEquivAt ℝ A V x).symm.toLinearEquiv.finiteDimensional

variable [FiniteDimensional ℝ E] [SecondCountableTopology M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    [ContMDiffVectorBundle ∞ A V 𝓘(ℝ,E)] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ A V]
    {g : BilinearField 𝓘(ℝ,E) M} (hg : IsRiemannian 𝓘(ℝ,E) g)
    (D : CovariantDerivative 𝓘(ℝ,E) A V) (hD : Current.SmoothConnection D)
    (hm : D.IsMetricCompatible)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (e : OrthonormalBasis κ ℝ E)

/-- On a real bundle the same construction applies to the actual extended
connection. Its generator acts by minus the trace on every complexified
compact smooth test. -/
theorem generator :
    letI : ∀ x, FiniteDimensional ℝ (V x) := fibreFinite A V
    letI : ∀ x, InnerProductSpace ℝ (Fibres V x) := fun _ => InnerProductSpace.complexToReal
    let h := smoothAction A V I
    let C := coordinates A V I
    let G := volumeGraph hg (connection D) (smooth D hD) h (complex D) C e
    let F := closedForm hg (connection D) (smooth D hD) (compatible D hm) h (complex D) C e
    Function.Injective G.lift ∧ DenseRange G.lift ∧ CompleteSpace G.Domain ∧
      (∀ s, ‖G.lift s‖ ^ 2 = ‖G.val s‖ ^ 2 + ‖G.grad s‖ ^ 2) ∧
      (∀ u v, F.q u v = ⟪G.gradient v,G.gradient u⟫_ℂ) ∧
      ∀ s : h.tests, ∃ hs : G.val s ∈ F.generator.domain,
        F.generator ⟨G.val s,hs⟩ = G.val (negativeTrace hg (connection D) (smooth D hD) h s) := by
  letI : ∀ x, FiniteDimensional ℝ (V x) := fibreFinite A V
  letI : ∀ x, InnerProductSpace ℝ (Fibres V x) := fun _ => InnerProductSpace.complexToReal
  let h := smoothAction A V I
  let C := coordinates A V I
  obtain ⟨hi,hd,hc,hn⟩ := completion hg (connection D) (smooth D hD) h (complex D) C e
  exact ⟨hi,hd,hc,hn,
    closedForm_energy hg (connection D) (smooth D hD) (compatible D hm) h (complex D) C e,
    generator_test hg (connection D) (smooth D hD) (compatible D hm) h (complex D) C e⟩

end Curvature.Heat.Hermitian.Complexification
