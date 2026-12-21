import Curvature.Heat.Hermitian.FormTests
import Curvature.Heat.HermitianDensity.Separation
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Density for the bundle and its covector bundle

Lemma 36.1 (`st:fm039-1:closed-gradient-form`). In both spaces the
real part of the integral pairing against smooth tests detects all
of a section. For the covector bundle the real fibre functional is
the real part of the Hilbert–Schmidt pairing, independently of the
choice of measured tangent frame.
-/

open Filter MeasureTheory Bundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold

noncomputable section

namespace Curvature.Heat.Hermitian

open Hilbert.Sections

attribute [local instance] InnerProductSpace.complexToReal

variable {D H M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace H] {I : ModelWithCorners ℝ D H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {P : M → Type*} [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℂ (P x)]
    [FiberBundle A P] [VectorBundle ℝ A P] [ContMDiffVectorBundle ∞ A P I]
    [IsContMDiffRiemannianBundle I ∞ A P]
    {m : ℕ} (C : Coordinates A P m) (μ : Measure M) [IsLocallyFiniteMeasure μ]

theorem SmoothAction.test_dense (h : SmoothAction I A P) :
    DenseRange (h.testClass μ C) := by
  refine dense_of_integral_pairing _ fun q hq => ?_
  obtain ⟨W,hW,rfl⟩ := C.exists_classOf q
  have hz : ∀ᵐ x ∂μ, ∀ v, ⟪W x,v⟫_ℝ = 0 := by
    refine separate I A (fun x => innerₛₗ ℝ (W x)) fun s hs hk => ?_
    let t : h.tests := ⟨s,hs,hk⟩
    obtain ⟨hi,he,_⟩ := C.classOf_pairing (h.test_mem μ t) hW
    refine ⟨hi.re,?_⟩
    change (∫ x, (⟪W x,t.val x⟫_ℂ).re ∂μ) = 0
    refine (integral_re hi).trans ?_
    rw [← he]
    exact congrArg Complex.re (hq t)
  rw [← C.classOf_zero μ]
  exact (C.classOf_eq_iff _ _).mpr (hz.mono fun x hx => inner_self_eq_zero.mp (hx (W x)))

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : M → Type*} [TopologicalSpace (TotalSpace E T)] [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [FiberBundle E T] [VectorBundle ℝ E T]
    [ContMDiffVectorBundle ∞ E T I] [IsContMDiffRiemannianBundle I ∞ E T]
    {d : ℕ} (U : Frame E T d)

private def formFunctional (W : Form T P) (x : M) : (T x →L[ℝ] P x) →ₗ[ℝ] ℝ where
  toFun Z := ∑ i, ⟪W x (basis U x i), Z (basis U x i)⟫_ℝ
  map_add' Z Z' := by simp only [add_apply,inner_add_right,Finset.sum_add_distrib]
  map_smul' c Z := by
    simp only [smul_apply,inner_smul_right,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]

omit [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [FiberBundle E T] [VectorBundle ℝ E T] in
private theorem formFunctional_eq (W Z : Form T P) (x : M) :
    formFunctional U W x (Z x) = (formPair U Z W x).re := by
  rw [formPair,Complex.re_sum]
  rfl

variable (I) in
theorem formTest_dense : DenseRange (formTestClass I C U μ) := by
  refine dense_of_integral_pairing _ fun q hq => ?_
  let W := C.formRepresentative U q
  have hW : MemForm A U μ W := C.mem_formRepresentative U q
  have hz : ∀ᵐ x ∂μ, ∀ v, formFunctional U W x v = 0 := by
    refine separate I (E →L[ℝ] A) (formFunctional U W) fun Z hZ hk => ?_
    let t : formTests I E A T P := ⟨Z,hZ,hk⟩
    obtain ⟨hi,he⟩ := C.formClassOf_pairing U (formTest_mem I C U μ t) hW
    have hfun : (fun x => formFunctional U W x (Z x)) = fun x => (formPair U t.val W x).re :=
      funext (formFunctional_eq U W Z)
    rw [hfun]
    refine ⟨hi.re,?_⟩
    refine (integral_re hi).trans ?_
    rw [← he]
    have heq : C.formClassOf U hW = q := C.formClassOf_representative U q
    rw [heq]
    exact hq t
  apply norm_eq_zero.mp
  rw [← sq_eq_zero_iff,← C.formClassOf_representative U q,C.formClassOf_norm_sq]
  have he : (fun x => formNorm U W x ^ 2) =ᵐ[μ] 0 := by
    filter_upwards [hz] with x hx
    have hh := hx (W x)
    rw [formFunctional_eq,formPair_self,Complex.ofReal_re] at hh
    exact hh
  exact (integral_congr_ae he).trans (integral_zero M ℝ)

end Forms
end Curvature.Heat.Hermitian
