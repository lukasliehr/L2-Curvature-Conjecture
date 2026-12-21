import Curvature.Heat.Background.Integration
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Analysis for regional curvature estimates

Remark `st:a2-curvature-atoms:background`. For complete spaces
`Heat.Background.map_integral` gives the commutation with integration,
in particular for the real part. Item (3) is `Heat.Background.tonelli`
with only the inner measure s-finite. The estimates here include
infinite norms and empty finite sums.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Regional.Background

variable {X E F G ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : X → E} {g : X → F} {p q r : ℝ≥0∞}

theorem integrable_map {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (L : E →L[𝕜] F) (hf : Integrable f μ) :
    Integrable (L ∘ f) μ := L.integrable_comp hf

theorem integral_norm [NormedSpace ℝ E] (f : X → E) :
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _

theorem add [NormedSpace ℝ E] {u : X → E} (hf : Integrable f μ) (hu : Integrable u μ) :
    Integrable (fun x => f x + u x) μ ∧
      (∫ x, f x + u x ∂μ) = (∫ x, f x ∂μ) + ∫ x, u x ∂μ :=
  ⟨hf.add hu,integral_add hf hu⟩

theorem sum [NormedSpace ℝ E] {s : Finset ι} {u : ι → X → E}
    (hu : ∀ i ∈ s, Integrable (u i) μ) :
    Integrable (fun x => ∑ i ∈ s, u i x) μ ∧
      (∫ x, ∑ i ∈ s, u i x ∂μ) = ∑ i ∈ s, ∫ x, u i x ∂μ :=
  ⟨integrable_finsetSum s hu,integral_finsetSum s hu⟩

theorem extended {A : Type*} [ENorm A] (u : X → A) :
    eLpNorm u 0 μ = 0 ∧ eLpNorm u ⊤ μ = essSup (fun x => ‖u x‖ₑ) μ ∧
      ∀ p : ℝ≥0∞, 0 < p → p < ⊤ →
        eLpNorm u p μ = (∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
  ⟨eLpNorm_exponent_zero,eLpNorm_exponent_top,fun _ hp h =>
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp.ne' h.ne⟩

theorem holder (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (b : E → F → G) (hc : Continuous (Function.uncurry b)) (c : ℝ≥0)
    (hb : ∀ᵐ x ∂μ, ‖b (f x) (g x)‖ ≤ c * ‖f x‖ * ‖g x‖)
    [ENNReal.HolderTriple p q r] :
    AEStronglyMeasurable (fun x => b (f x) (g x)) μ ∧
      eLpNorm (fun x => b (f x) (g x)) r μ ≤ c * eLpNorm f p μ * eLpNorm g q μ :=
  ⟨hc.comp_aestronglyMeasurable (hf.prodMk hg),
    eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm hf hg b c hb⟩

theorem scalar_holder {𝕜 : Type*} [NormedField 𝕜] {u v : X → 𝕜}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    [ENNReal.HolderTriple p q r] :
    eLpNorm (fun x => u x * v x) r μ ≤ eLpNorm u p μ * eLpNorm v q μ := by
  simpa using (holder (p := p) (q := q) (r := r) hu hv (· * ·) continuous_mul 1
    (.of_forall fun _ => by simp [norm_mul])).2

theorem triples (p : ℝ≥0∞) :
    ENNReal.HolderTriple 6 6 3 ∧ ENNReal.HolderTriple 3 6 2 ∧ ENNReal.HolderTriple ⊤ p p :=
  ⟨ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩,
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩,inferInstance⟩

theorem borel [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hf : Measurable f) : StronglyMeasurable f ∧ AEStronglyMeasurable f μ :=
  ⟨hf.stronglyMeasurable,hf.aestronglyMeasurable⟩

theorem length (hf : AEStronglyMeasurable f μ) (p : ℝ≥0∞) :
    AEStronglyMeasurable (fun x => ‖f x‖) μ ∧
      eLpNorm (fun x => ‖f x‖) p μ = eLpNorm f p μ ∧
      ((∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) → eLpNorm f p μ ≤ eLpNorm g p μ) :=
  ⟨hf.norm,eLpNorm_norm _,eLpNorm_mono_ae⟩

theorem finite_triangle {A : Type*} [TopologicalSpace A] [ESeminormedAddCommMonoid A]
    [ContinuousAdd A] {s : Finset ι} {u : ι → X → A}
    (hu : ∀ i ∈ s, AEStronglyMeasurable (u i) μ) (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑ i ∈ s, u i x) p μ ≤ ∑ i ∈ s, eLpNorm (u i) p μ := by
  rw [show (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, u i from
    funext fun _ => (Finset.sum_apply _ _ _).symm]
  exact eLpNorm_sum_le hu hp

theorem cauchy (s : Finset ι) (u v : ι → ℝ) :
    (∑ i ∈ s, u i * v i)^2 ≤ (∑ i ∈ s, u i ^ 2) * ∑ i ∈ s, v i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s u v

section Differential

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] {x : E}

theorem derivative_product {s : Finset ι} (a : ι → ℝ) {u v : ι → E → ℝ}
    {U V : ι → E →L[ℝ] ℝ} (hu : ∀ i ∈ s, HasFDerivAt (u i) (U i) x)
    (hv : ∀ i ∈ s, HasFDerivAt (v i) (V i) x) :
    HasFDerivAt (fun y => ∑ i ∈ s, a i * (u i y * v i y))
      (∑ i ∈ s, a i • (u i x • V i + v i x • U i)) x :=
  HasFDerivAt.fun_sum fun i hi => ((hu i hi).mul (hv i hi)).const_mul (a i)

theorem derivative_comp {u : E → F} {v : F → G} {U : E →L[ℝ] F} {V : F →L[ℝ] G}
    (hu : HasFDerivAt u U x) (hv : HasFDerivAt v V (u x)) :
    HasFDerivAt (v ∘ u) (V.comp U) x := hv.comp x hu

end Differential
end Curvature.Regional.Background
