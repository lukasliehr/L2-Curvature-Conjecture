import Curvature.Heat.HermitianParts.Real

/-!
# Integration by parts for smooth Hermitian bundles

Lemma 36.1 (`st:fm039-1:closed-gradient-form`). The underlying real
connection gives the real part of the desired identity. Applying
the same argument after multiplication by the constant −i gives
the imaginary part, with the first-linear convention.
-/

open Filter MeasureTheory Bundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology
noncomputable section

namespace Curvature.Heat.Hermitian.Parts
open Observer

private theorem combine {M : Type*} [MeasurableSpace M] {μ : Measure M} {f k : M → ℂ}
    (hr : Integrable (fun x => (f x).re) μ ∧ Integrable (fun x => (k x).re) μ ∧
        (∫ x, (f x).re ∂μ) = ∫ x, (k x).re ∂μ)
    (hi : Integrable (fun x => (f x).im) μ ∧ Integrable (fun x => (k x).im) μ ∧
        (∫ x, (f x).im ∂μ) = ∫ x, (k x).im ∂μ) :
    Integrable f μ ∧ Integrable k μ ∧ (∫ x, f x ∂μ) = ∫ x, k x ∂μ := by
  have hf : Integrable f μ := Integrable.re_im_iff.mp ⟨hr.1,hi.1⟩
  have hk : Integrable k μ := Integrable.re_im_iff.mp ⟨hr.2.1,hi.2.1⟩
  refine ⟨hf,hk,Complex.ext ?_ ?_⟩
  · exact (integral_re hf).symm.trans (hr.2.2.trans (integral_re hk))
  · exact (integral_im hf).symm.trans (hi.2.2.trans (integral_im hk))

attribute [local instance] InnerProductSpace.complexToReal

private theorem imag_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (v w : V) :
    (⟪v,w⟫_ℂ).im = ⟪v,(-Complex.I) • w⟫_ℝ := by
  change _ = (inner ℂ v ((-Complex.I) • w)).re
  rw [inner_smul_right,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {P : M → Type*} [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℂ (P x)]
    [FiberBundle A P] [VectorBundle ℝ A P]
    {g : BilinearField 𝓘(ℝ,E) M}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : M} {U : Set M}
    (hg : IsRiemannian 𝓘(ℝ,E) g) (D : CovariantDerivative 𝓘(ℝ,E) A P)
    {X : ι → ∀ p : M, TangentSpace 𝓘(ℝ,E) p}
    {Z : ∀ p : M, TangentSpace 𝓘(ℝ,E) p →L[ℝ] P p}
local notation "I" => 𝓘(ℝ,E)

variable [ContMDiffVectorBundle ∞ A P 𝓘(ℝ,E)] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ A P]
    [FiniteDimensional ℝ A]
variable {s : ∀ p : M, P p}
    (hZ : ContMDiff 𝓘(ℝ,E) ((𝓘(ℝ,E)).prod 𝓘(ℝ,E →L[ℝ] A)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] A) p (Z p)))
    (hs : ContMDiff 𝓘(ℝ,E) ((𝓘(ℝ,E)).prod 𝓘(ℝ,A)) ∞
      (fun p => TotalSpace.mk' A p (s p)))
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M]
    {κ : Type*} [Fintype κ] [DecidableEq κ]

include hZ hs in
theorem integrable_parts (hD : Current.SmoothConnection D) (hm : D.IsMetricCompatible)
    (h : SmoothAction I A P) (hc : ComplexConnection D)
    (hk : Supported s ∨ Supported Z) (e : OrthonormalBasis κ ℝ E)
    (b : ∀ x : M, Basis ι ℝ (TangentSpace I x))
    (hb : ∀ x, OrthoFrame (g x).toBilinForm (b x)) :
    Integrable (fun x => ∑ i, ⟪Z x (b x i),D s x (b x i)⟫_ℂ) (hg.volumeMeasure e) ∧
    Integrable (fun x => ⟪adjoint hg D Z hZ x,s x⟫_ℂ) (hg.volumeMeasure e) ∧
      (∫ x, ∑ i, ⟪Z x (b x i),D s x (b x i)⟫_ℂ ∂hg.volumeMeasure e) =
        ∫ x, ⟪adjoint hg D Z hZ x,s x⟫_ℂ ∂hg.volumeMeasure e := by
  apply combine
  · simp only [Complex.re_sum]
    exact real_integral hg D hZ hs hD hm hk e b hb
  · have hs' : ContMDiff I ((I).prod 𝓘(ℝ,A)) ∞
        (fun p => TotalSpace.mk' A p (((-Complex.I) • s) p)) := (h (-Complex.I)).comp hs
    have hk' : Supported ((-Complex.I) • s) ∨ Supported Z := by
      refine hk.imp_left ?_
      rintro ⟨K,hK,h₀⟩
      exact ⟨K,hK,fun p hp => by rw [Pi.smul_apply,h₀ p hp,smul_zero]⟩
    have hi := real_integral hg D hZ hs' hD hm hk' e b hb
    simp only [Complex.im_sum,imag_pair]
    simp only [hc (-Complex.I) s hs,Pi.smul_apply] at hi
    exact hi

include hZ hs in
theorem integral (hD : Current.SmoothConnection D) (hm : D.IsMetricCompatible)
    (h : SmoothAction I A P) (hc : ComplexConnection D)
    (hk : Supported s ∨ Supported Z) (e : OrthonormalBasis κ ℝ E)
    (b : ∀ x : M, Basis ι ℝ (TangentSpace I x))
    (hb : ∀ x, OrthoFrame (g x).toBilinForm (b x)) :
    (∫ x, ∑ i, ⟪Z x (b x i),D s x (b x i)⟫_ℂ ∂hg.volumeMeasure e) =
      ∫ x, ⟪adjoint hg D Z hZ x,s x⟫_ℂ ∂hg.volumeMeasure e :=
  (integrable_parts hg D hZ hs hD hm h hc hk e b hb).2.2

end Curvature.Heat.Hermitian.Parts
