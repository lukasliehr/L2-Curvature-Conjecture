import Curvature.Fourier.TimeSlices.Closed

/-!
# Testing one factor and representing the resulting integral

For a fixed test the inner integrals are represented by a true
Bochner integral in the L² space of the second factor.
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


omit [NormedSpace ℝ A] [NormedSpace ℝ B] [BorelSpace A] [BorelSpace B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] in
theorem rectangle_measure (U : Opens A) (V : Opens B)
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] :
    (μ.prod ν).restrict (rectangle U V) = (μ.restrict U).prod (ν.restrict V) :=
  (Measure.prod_restrict _ _).symm

omit [CompleteSpace E] in
theorem product_integral (hf : MemLp f 2 ((μ.restrict U).prod (ν.restrict V)))
    (φ : 𝓓(U,ℝ)) (ψ : 𝓓(V,ℝ)) :
    (∫ z, (φ z.1 * ψ z.2) • f z ∂(μ.restrict U).prod (ν.restrict V)) =
      ∫ y in (V : Set B), ψ y • (∫ x in (U : Set A), φ x • f (x,y) ∂μ) ∂ν := by
  have hm := test_mem (μ.prod ν) (productTest φ ψ)
  rw [rectangle_measure] at hm
  refine (integral_prod_symm _ (test_product hm hf)).trans ?_
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [← integral_smul]
  exact integral_congr_ae (.of_forall fun x => by
    change (φ x * ψ y) • f (x,y) = _
    rw [mul_comm,mul_smul])

def testClass (μ : Measure A) (ν : Measure B) (V : Opens B)
    (φ : 𝓓(U,ℝ)) (f : A × B → E) : Lp E 2 (ν.restrict V) :=
  ∫ x in (U : Set A), φ x • slice (ν.restrict V) f x ∂μ

variable [SeparableSpace E] [SeparableSpace (Lp ℝ 2 (ν.restrict V))]

omit [BorelSpace B] in
theorem testClass_ae (hf : MemLp f 2 ((μ.restrict U).prod (ν.restrict V)))
    (hs : StronglyMeasurable f) (φ : 𝓓(U,ℝ)) :
    (fun y => ∫ x in (U : Set A), φ x • f (x,y) ∂μ) =ᵐ[ν.restrict V] testClass μ ν V φ f := by
  have hh := (Fourier.ProductL2.mem_slice hs hf).1
  have he := (slice_mem hs hf).mono fun _ hx => (coe_slice hx).symm
  exact (integrate_pair hh hs he φ.continuous.stronglyMeasurable (test_mem μ φ)).2.2.2

theorem class_test (hf : MemLp f 2 ((μ.restrict U).prod (ν.restrict V)))
    (hs : StronglyMeasurable f) (φ : 𝓓(U,ℝ)) (ψ : 𝓓(V,ℝ)) :
    (∫ z in (rectangle U V : Set (A × B)), productTest φ ψ z • f z ∂μ.prod ν) =
      ∫ y in (V : Set B), ψ y • testClass μ ν V φ f y ∂ν := by
  rw [rectangle_measure]
  exact (product_integral hf φ ψ).trans
    (integral_congr_ae ((testClass_ae hf hs φ).mono fun y hy => congrArg (ψ y • ·) hy))

theorem class_equation (hf : MemLp f 2 ((μ.restrict U).prod (ν.restrict V)))
    (hg : MemLp g 2 ((μ.restrict U).prod (ν.restrict V)))
    (hs : StronglyMeasurable f) (ht : StronglyMeasurable g)
    (hw : HasWeakDeriv (μ.prod ν) (rectangle U V) [(d,0)] f g) (φ : 𝓓(U,ℝ)) :
    testClass μ ν V φ g = -testClass μ ν V (testD [d] φ) f := by
  let G := testClass μ ν V φ g
  let F := testClass μ ν V (testD [d] φ) f
  have hr := hf
  have hv := hg
  rw [← rectangle_measure] at hr hv
  have h (ψ : 𝓓(V,ℝ)) :
      (∫ y in (V : Set B), ψ y • G y ∂ν) = -(∫ y in (V : Set B), ψ y • F y ∂ν) := by
    have hh := (relation_iff hr hv).mp hw (productTest φ ψ)
    have hd : testD [(d,0)] (productTest φ ψ) = productTest (testD [d] φ) ψ :=
      TestFunction.ext (productTest_derivative φ ψ d)
    rw [relation,hd,class_test hg ht,class_test hf hs] at hh
    exact hh
  have hm := (Lp.memLp G).add (Lp.memLp F)
  have he : (⇑G + ⇑F) =ᵐ[ν.restrict V] 0 := by
    refine Sobolev.test_separation
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hm.locallyIntegrable (by norm_num))) ?_
    intro ψ
    simp only [Pi.add_apply,smul_add]
    rw [integral_add (test_product (test_mem ν ψ) (Lp.memLp G))
      (test_product (test_mem ν ψ) (Lp.memLp F)),h,neg_add_cancel]
  apply eq_neg_of_add_eq_zero_left
  exact Lp.ext ((Lp.coeFn_add G F).trans (he.trans (Lp.coeFn_zero _ _ _).symm))

end Curvature.Fourier.TimeSlices
