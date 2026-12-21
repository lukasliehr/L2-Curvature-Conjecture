import Curvature.Fourier.TimeSlices.Factor

/-!
# Weak differentiation in the first factor

An identity in the slice L² space for each fixed test is
equivalent to weak differentiation on almost every section.
The exceptional set is independent of the test.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Fourier.TimeSlices
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Sobolev (HasWeakDeriv testD test_integral_eq)
open Fourier.ProductL2 (slice slice_mem coe_slice)
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {U : Opens A} {V : Opens B}

variable [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {μ : Measure A} {ν : Measure B} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : A × B → E} {d : A}


omit [BorelSpace A] [BorelSpace B] [NormedSpace ℝ E] [CompleteSpace E] in
theorem mem_swap (hf : MemLp f 2 ((μ.restrict U).prod (ν.restrict V))) :
    MemLp (f ∘ Prod.swap) 2 ((ν.restrict V).prod (μ.restrict U)) :=
  hf.comp_measurePreserving Measure.measurePreserving_swap

omit [BorelSpace A] [BorelSpace B] [NormedSpace ℝ E] [CompleteSpace E] in
theorem mem_section (hf : MemLp f 2 ((μ.restrict U).prod (ν.restrict V)))
    (hs : StronglyMeasurable f) :
    ∀ᵐ y ∂ν.restrict V, MemLp (fun x => f (x,y)) 2 (μ.restrict U) :=
  slice_mem (hs.comp_measurable measurable_swap) (mem_swap hf)

omit [CompleteSpace E] in
theorem section_implies (hf : MemLp f 2 ((μ.restrict U).prod (ν.restrict V)))
    (hg : MemLp g 2 ((μ.restrict U).prod (ν.restrict V)))
    (hs : StronglyMeasurable f) (ht : StronglyMeasurable g)
    (hw : ∀ᵐ y ∂ν.restrict V,
      HasWeakDeriv μ U [d] (fun x => f (x,y)) (fun x => g (x,y))) :
    HasWeakDeriv (μ.prod ν) (rectangle U V) [(d,0)] f g := by
  have hr := hf
  have hp := hg
  rw [← rectangle_measure] at hr hp
  refine (relation_iff hr hp).mpr fun φ => ?_
  have hi := test_mem (μ.prod ν) φ
  have hj := test_mem (μ.prod ν) (testD [(d,0)] φ)
  rw [rectangle_measure] at hi hj
  rw [relation,rectangle_measure,integral_prod_symm _ (test_product hi hg),
    integral_prod_symm _ (test_product hj hf),← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hw,mem_section hf hs,mem_section hg ht] with y hy hf' hg'
  have he := (relation_iff hf' hg').mp hy (sectionTest φ y)
  simp only [relation,sectionTest_derivative] at he
  exact he

variable [SeparableSpace E] [SeparableSpace (Lp ℝ 2 (ν.restrict V))]
    [SeparableSpace (Lp ℝ 2 (μ.restrict U))]

omit [BorelSpace B] in
theorem class_implies (hf : MemLp f 2 ((μ.restrict U).prod (ν.restrict V)))
    (hg : MemLp g 2 ((μ.restrict U).prod (ν.restrict V)))
    (hs : StronglyMeasurable f) (ht : StronglyMeasurable g)
    (hw : ∀ φ : 𝓓(U,ℝ), testClass μ ν V φ g = -testClass μ ν V (testD [d] φ) f) :
    ∀ᵐ y ∂ν.restrict V, HasWeakDeriv μ U [d] (fun x => f (x,y)) (fun x => g (x,y)) := by
  obtain ⟨φ,hφ⟩ := countable_tests (μ := μ) (U := U) (E := E) d
  have h (i : ℕ) : ∀ᵐ y ∂ν.restrict V, relation μ d (fun x => f (x,y)) (fun x => g (x,y)) (φ i) := by
    have he := testClass_ae hg ht (φ i)
    rw [hw] at he
    filter_upwards [he,Lp.coeFn_neg (testClass μ ν V (testD [d] (φ i)) f),
      testClass_ae hf hs (testD [d] (φ i))] with y hy h₁ h₂
    exact hy.trans (h₁.trans (congrArg Neg.neg h₂.symm))
  filter_upwards [ae_all_iff.mpr h,mem_section hf hs,mem_section hg ht] with y hy hf' hg'
  exact hφ _ _ hf' hg' hy

theorem weak_iff_class (hf : MemLp f 2 ((μ.restrict U).prod (ν.restrict V)))
    (hg : MemLp g 2 ((μ.restrict U).prod (ν.restrict V)))
    (hs : StronglyMeasurable f) (ht : StronglyMeasurable g) :
    HasWeakDeriv (μ.prod ν) (rectangle U V) [(d,0)] f g ↔
      ∀ φ : 𝓓(U,ℝ), testClass μ ν V φ g = -testClass μ ν V (testD [d] φ) f :=
  ⟨fun h => class_equation hf hg hs ht h,
    fun h => section_implies hf hg hs ht (class_implies hf hg hs ht h)⟩

theorem weak_iff_section (hf : MemLp f 2 ((μ.restrict U).prod (ν.restrict V)))
    (hg : MemLp g 2 ((μ.restrict U).prod (ν.restrict V)))
    (hs : StronglyMeasurable f) (ht : StronglyMeasurable g) :
    HasWeakDeriv (μ.prod ν) (rectangle U V) [(d,0)] f g ↔
      ∀ᵐ y ∂ν.restrict V, HasWeakDeriv μ U [d] (fun x => f (x,y)) (fun x => g (x,y)) :=
  ⟨fun h => class_implies hf hg hs ht (class_equation hf hg hs ht h),
    section_implies hf hg hs ht⟩

end Curvature.Fourier.TimeSlices
