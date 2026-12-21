import Curvature.Heat.Dilation
import Curvature.Heat.MeasureLimits
import Curvature.Heat.Holder
import Curvature.Fourier.Background.MeasureRules
import Curvature.Fourier.Background.Transforms
import Curvature.Parabolic.Background.Bochner
import Curvature.Measure.BallVolume
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integral and adjoint rules for the heat operator

Items (6a)–(6e), (6g)–(6h), (7) and (8) of `st:heat-a:background`.
Hilbert pairings are first-linear on both sides of each identity.
The indices of a directed family may form any countable type.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
noncomputable section

namespace Curvature.Heat.Background
open Sobolev (pairing)

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

section Nonnegative

theorem limits {h : ℕ → X → ℝ≥0∞} (hh : ∀ i, AEMeasurable (h i) μ) :
    (Monotone h → (∫⁻ x, ⨆ i, h i x ∂μ) = ⨆ i, ∫⁻ x, h i x ∂μ) ∧
    (∫⁻ x, liminf (fun i => h i x) atTop ∂μ) ≤ liminf (fun i => ∫⁻ x, h i x ∂μ) atTop :=
  ⟨fun hm => lintegral_iSup_directed hh hm.directed_le,lintegral_liminf_le' hh⟩

theorem countable [Countable ι] {h : ι → X → ℝ≥0∞} (hh : ∀ i, AEMeasurable (h i) μ) :
    (Directed (· ≤ ·) h → (∫⁻ x, ⨆ i, h i x ∂μ) = ⨆ i, ∫⁻ x, h i x ∂μ) ∧
    (∫⁻ x, ∑' i, h i x ∂μ) = ∑' i, ∫⁻ x, h i x ∂μ :=
  ⟨lintegral_iSup_directed hh,lintegral_tsum hh⟩

theorem tonelli [SFinite ν] {h : X × Y → ℝ≥0∞} (hh : AEMeasurable h (μ.prod ν)) :
    AEMeasurable (fun x => ∫⁻ y, h (x,y) ∂ν) μ ∧
    (Measurable h → Measurable (fun x => ∫⁻ y, h (x,y) ∂ν)) ∧
    (∫⁻ z, h z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, h (x,y) ∂ν ∂μ :=
  ⟨hh.lintegral_prod_right',fun h => h.lintegral_prod_right',lintegral_prod h hh⟩

theorem tonelli_both [SFinite μ] [SFinite ν] {h : X × Y → ℝ≥0∞} (hh : AEMeasurable h (μ.prod ν)) :
    (∫⁻ x, ∫⁻ y, h (x,y) ∂ν ∂μ) = ∫⁻ y, ∫⁻ x, h (x,y) ∂μ ∂ν :=
  (lintegral_prod h hh).symm.trans (lintegral_prod_symm h hh)

theorem disk (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume (Metric.ball x r) = ENNReal.ofReal ((max r 0)^2 * Real.pi) := by
  rw [(ball_volume_two_three (Or.inl rfl) x r).1,unitBallVolume_two,mul_comm]

end Nonnegative

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem dominated [NormedSpace ℝ E] [CompleteSpace E] {u : ℕ → X → E}
    {f : X → E} {b : X → ℝ} (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hb : Integrable b μ) (h : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ b x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    (∀ n, Integrable (u n) μ) ∧ Integrable f μ ∧
      Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  ⟨(Fourier.dominated_integration hu ht hb h).1,Parabolic.dominated_convergence hu hb h ht⟩

theorem fubini [SFinite μ] [SFinite ν] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X × Y → E} (hf : Integrable f (μ.prod ν)) :
    (∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν) ∧
    (∀ᵐ y ∂ν, Integrable (fun x => f (x,y)) μ) ∧
    Integrable (fun x => ∫ y, f (x,y) ∂ν) μ ∧
    Integrable (fun y => ∫ x, f (x,y) ∂μ) ν ∧
    (∫ z, f z ∂μ.prod ν) = (∫ x, ∫ y, f (x,y) ∂ν ∂μ) ∧
    (∫ z, f z ∂μ.prod ν) = ∫ y, ∫ x, f (x,y) ∂μ ∂ν :=
  ⟨hf.prod_right_ae,hf.prod_left_ae,hf.integral_prod_left,hf.integral_prod_right,
    integral_prod f hf,integral_prod_symm f hf⟩

theorem lp [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    CompleteSpace (Lp E p μ) ∧ ∀ f : Lp E p μ,
      (p < ⊤ → ‖f‖ = ((∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)).toReal) ∧
      (p = ⊤ → ‖f‖ = (essSup (fun x => ‖f x‖ₑ) μ).toReal) := by
  refine ⟨inferInstance, fun f => ⟨fun h => ?_,fun h => ?_⟩⟩
  · rw [Lp.norm_def,Parabolic.extended_norm_finite Fact.out h]
  · subst p
    rw [Lp.norm_def,Parabolic.extended_norm_top]

variable {𝕜 : Type*} [RCLike 𝕜]

theorem l2 [InnerProductSpace 𝕜 E] (u v : Lp E 2 μ) :
    Integrable (fun x => pairing 𝕜 (u x) (v x)) μ ∧
      pairing 𝕜 u v = ∫ x, pairing 𝕜 (u x) (v x) ∂μ :=
  ⟨L2.integrable_inner v u,L2.inner_def v u⟩

theorem map_integral [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F] (L : E →L[𝕜] F) {f : X → E} (hf : Integrable f μ) :
    Integrable (L ∘ f) μ ∧ (∫ x, L (f x) ∂μ) = L (∫ x, f x ∂μ) ∧
      ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ :=
  ⟨L.integrable_comp hf,L.integral_comp_comm hf,norm_integral_le_integral_norm _⟩

theorem bounded_operators [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] : CompleteSpace (E →L[𝕜] F) := by infer_instance

theorem adjoint_iff [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
    [CompleteSpace E] (A : E →ₗ.[𝕜] F) (hd : Dense (A.domain : Set E)) (z : F) (w : E) :
    (∃ h : z ∈ A.adjoint.domain, A.adjoint ⟨z,h⟩ = w) ↔
      ∀ u : A.domain, pairing 𝕜 (A u) z = pairing 𝕜 (u : E) w := by
  constructor
  · rintro ⟨h,rfl⟩ u
    exact (LinearPMap.adjoint_isFormalAdjoint hd ⟨z,h⟩ u).symm
  · intro h
    have hz : z ∈ A.adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists z ⟨w,fun u => (h u).symm⟩
    exact ⟨hz,LinearPMap.adjoint_apply_eq hd ⟨z,hz⟩ (fun u => (h u).symm)⟩

theorem time_linear [NormedSpace 𝕜 E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v : Heat.Time → E} (hu : Integrable u timeMeasure) (hv : Integrable v timeMeasure)
    (c : 𝕜) :
    (∫ t, (u t + v t) ∂timeMeasure) = (∫ t, u t ∂timeMeasure) + (∫ t, v t ∂timeMeasure) ∧
    (∫ t, c • u t ∂timeMeasure) = c • ∫ t, u t ∂timeMeasure := by
  refine ⟨integral_add hu hv,?_⟩
  let L : E →L[𝕜] E := c • ContinuousLinearMap.id 𝕜 E
  exact L.integral_comp_comm hu

end Curvature.Heat.Background
