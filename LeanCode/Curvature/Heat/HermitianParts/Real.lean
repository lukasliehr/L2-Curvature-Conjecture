import Curvature.Heat.HermitianParts.Divergence

/-!
# Real integration by parts on a Riemannian manifold

Lemma 36.1 (`st:fm039-1:closed-gradient-form`). The global divergence
identity applies to the constant multiplier one since at least one
input has compact support. No bound on a noncompact section is needed.
-/

open Filter MeasureTheory Bundle Module Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology
noncomputable section

namespace Curvature.Heat.Hermitian.Parts
open Observer

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {P : M → Type*} [TopologicalSpace (TotalSpace A P)]
    [∀ x, NormedAddCommGroup (P x)] [∀ x, InnerProductSpace ℝ (P x)]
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
omit [FiniteDimensional ℝ A] [ContMDiffVectorBundle ∞ A P 𝓘(ℝ,E)] in
theorem integral_divergence (hk : Supported s ∨ Supported Z) (e : OrthonormalBasis κ ℝ E) :
    Integrable (hg.divergence (current hg s Z)) (hg.volumeMeasure e) ∧
      (∫ x, hg.divergence (current hg s Z) x ∂hg.volumeMeasure e) = 0 := by
  obtain ⟨K,hK,h⟩ := current_supported hg hk
  have hc : IsCompact (vectorSupport (current hg s Z)) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal
      (fun p hp => by_contra fun hn => hp (h p hn)) hK.isClosed)
  have hc' : IsCompact (tsupport (fun _ : M => (1 : ℝ)) ∩ vectorSupport (current hg s Z)) :=
    hc.inter_left (isClosed_tsupport _)
  have hy := (current_smooth hg hZ hs).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨hi,_,he⟩ := hg.toSmoothMetric.global_parts e hy contMDiff_const hc'
  simpa only [one_mul,mvfderiv_const,zero_apply,integral_zero,neg_zero] using And.intro hi he

include hZ hs in
omit [FiniteDimensional ℝ A] [ContMDiffVectorBundle ∞ A P 𝓘(ℝ,E)] in
theorem adjoint_integrable (hD : Current.SmoothConnection D)
    (hk : Supported s ∨ Supported Z) (e : OrthonormalBasis κ ℝ E) :
    Integrable (fun x => ⟪adjoint hg D Z hZ x,s x⟫_ℝ) (hg.volumeMeasure e) := by
  letI : IsLocallyFiniteMeasure (hg.volumeMeasure e) :=
    (hg.toSmoothMetric.volumeMeasure_properties e).1
  have hv : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => ⟪adjoint hg D Z hZ x,s x⟫_ℝ) :=
    ContMDiff.inner_bundle (b := id) (v := adjoint hg D Z hZ) (w := s)
      (adjoint_smooth hg D hZ hD) hs
  apply hv.continuous.integrable_of_hasCompactSupport
  rcases hk with ⟨K,hK,h⟩|h
  · exact HasCompactSupport.intro hK (fun x hx => by rw [h x hx,inner_zero_right])
  · obtain ⟨K,hK,h⟩ := adjoint_supported hg D hZ h
    exact HasCompactSupport.intro hK (fun x hx => by rw [h x hx,inner_zero_left])

include hZ hs in
theorem real_integral (hD : Current.SmoothConnection D) (hm : D.IsMetricCompatible)
    (hk : Supported s ∨ Supported Z) (e : OrthonormalBasis κ ℝ E)
    (b : ∀ x : M, Basis ι ℝ (TangentSpace I x))
    (hb : ∀ x, OrthoFrame (g x).toBilinForm (b x)) :
    Integrable (fun x => ∑ i, ⟪Z x (b x i),D s x (b x i)⟫_ℝ) (hg.volumeMeasure e) ∧
    Integrable (fun x => ⟪adjoint hg D Z hZ x,s x⟫_ℝ) (hg.volumeMeasure e) ∧
      (∫ x, ∑ i, ⟪Z x (b x i),D s x (b x i)⟫_ℝ ∂hg.volumeMeasure e) =
        ∫ x, ⟪adjoint hg D Z hZ x,s x⟫_ℝ ∂hg.volumeMeasure e := by
  obtain ⟨hi,he⟩ := integral_divergence hg hZ hs hk e
  have hr := adjoint_integrable hg D hZ hs hD hk e
  have hd : (fun x => ∑ i, ⟪Z x (b x i),D s x (b x i)⟫_ℝ) =
      fun x => hg.divergence (current hg s Z) x + ⟪adjoint hg D Z hZ x,s x⟫_ℝ :=
    funext fun x => by rw [divergence hg D hZ hs hm (hb x),sub_add_cancel]
  rw [hd]
  exact ⟨hi.add hr,hr,(integral_add hi hr).trans (by rw [he,zero_add])⟩

end Curvature.Heat.Hermitian.Parts
