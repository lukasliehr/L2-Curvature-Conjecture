import Curvature.Heat.Hermitian.Pairing
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Smooth Hermitian bundles and compact tests

For `st:fm039-1:closed-gradient-form`, use the actual underlying smooth
real vector bundle. The real fibre metric is the real part of the given
Hermitian metric. Scalar multiplication by each fixed complex number
is a smooth endomorphism of its total space.
-/

open Filter MeasureTheory Bundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold

noncomputable section

namespace Curvature.Heat.Hermitian

open Hilbert.Sections

attribute [local instance] InnerProductSpace.complexToReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {P : M → Type*} [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℂ (P x)]
    [FiberBundle A P] [VectorBundle ℝ A P]

/-- Compact support in a possibly nontrivial bundle. -/
def Supported {V : M → Type*} [∀ x, Zero (V x)] (s : ∀ x, V x) : Prop :=
  ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, s x = 0

variable (I A P) in
def SmoothAction : Prop :=
  ∀ c : ℂ, ContMDiff (I.prod 𝓘(ℝ,A)) (I.prod 𝓘(ℝ,A)) ∞
    (fun z : TotalSpace A P => TotalSpace.mk' A z.1 (c • z.2))

variable (h : SmoothAction I A P)

namespace SmoothAction

/-- All smooth compactly supported sections with pointwise complex operations. -/
def tests : Submodule ℂ (∀ x, P x) where
  carrier := {s | ContMDiff I (I.prod 𝓘(ℝ,A)) ∞ (fun x => TotalSpace.mk' A x (s x)) ∧ Supported s}
  zero_mem' := ⟨contMDiff_zeroSection ℝ P, ∅, isCompact_empty, fun _ _ => rfl⟩
  add_mem' := by
    rintro s t ⟨hs,K,hK,hs'⟩ ⟨ht,L,hL,ht'⟩
    refine ⟨hs.add_section ht, K ∪ L, hK.union hL, fun x hx => ?_⟩
    rw [Pi.add_apply, hs' x (fun y => hx (.inl y)), ht' x (fun y => hx (.inr y)), add_zero]
  smul_mem' := by
    rintro c s ⟨hs,K,hK,hs'⟩
    refine ⟨(h c).comp hs, K, hK, fun x hx => ?_⟩
    rw [Pi.smul_apply, hs' x hx, smul_zero]

variable [metric : IsContMDiffRiemannianBundle I ∞ A P]

/-- The frame works for every measure, including Riemannian volume. -/
def coordinates [ContMDiffVectorBundle ∞ A P I] [FiniteDimensional ℝ A] [SecondCountableTopology M] :
    Coordinates A P (finrank ℝ A) where
  frame := Classical.choice (measurable_frame I (finBasis ℝ A))
  action c := (h c).continuous.borel_measurable

include metric in
theorem test_norm (s : h.tests) : Continuous (fun x => ‖s.val x‖) := by
  obtain ⟨g,hg,hge⟩ := metric.exists_contMDiff
  letI : IsContinuousRiemannianBundle A P := ⟨g,hg.continuous,hge⟩
  have hc := s.property.1.continuous
  have hi := Continuous.inner_bundle (F := A) (b := id) (v := s.val) (w := s.val) hc hc
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using! hi.sqrt

variable [MeasurableSpace M] [OpensMeasurableSpace M] [T2Space M] (μ : Measure M)
    [IsLocallyFiniteMeasure μ]

include metric in
theorem test_mem (s : h.tests) : MemL2 A μ s.val := by
  refine ⟨of_continuous s.property.1.continuous, (h.test_norm s).memLp_of_hasCompactSupport ?_⟩
  obtain ⟨K,hK,hs⟩ := s.property.2
  exact HasCompactSupport.intro hK (fun x hx => by rw [hs x hx, norm_zero])

variable {m : ℕ} (C : Coordinates A P m)

def testClass : h.tests →ₗ[ℂ] C.Space μ where
  toFun s := C.classOf (h.test_mem μ s)
  map_add' s t := C.classOf_add (h.test_mem μ s) (h.test_mem μ t)
  map_smul' c s := C.classOf_smul c (h.test_mem μ s)

theorem test_injective [μ.IsOpenPosMeasure] : Function.Injective (h.testClass μ C) := by
  intro s t hst
  have he := (C.classOf_eq_iff (h.test_mem μ s) (h.test_mem μ t)).mp hst
  have hn : (fun x => ‖(s-t).val x‖) =ᵐ[μ] (0 : M → ℝ) := by
    filter_upwards [he] with x hx
    change ‖s.val x - t.val x‖ = 0
    rw [hx, sub_self, norm_zero]
  have hz := Measure.eq_of_ae_eq hn (h.test_norm (s-t)) continuous_zero
  exact Subtype.ext (funext fun x => sub_eq_zero.mp (norm_eq_zero.mp (congrFun hz x)))

end SmoothAction
end Curvature.Heat.Hermitian
