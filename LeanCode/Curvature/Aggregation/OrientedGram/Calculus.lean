import Curvature.Aggregation.OrientedGram.Flux
import Curvature.Geometry.MetricTransport.Wave
import Curvature.Measure.Coarea.NullTransport.Derivative
import Curvature.Measure.Coarea.SlabDivergence.Maps
import Curvature.Optical.HessianProjection.Pair

/-!
# Scalar and null divergence rules for the ordered currents

Preparations for `st:x3-143:first-current` and `st:fm143-2:null-currents`. Derivatives of products,
of reciprocals and of logarithms at a point of the slab, caps included, compositions of C¹ scalars
up to the caps, the divergence `Div L = τ + L(log b)` for a positively normalized phase over any
normed model space, and the two identities `Div (aL) = aτ` and `□u = -aτ` with `a = b⁻¹`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Aggregation.OrientedGram

open Coarea (NullSetting IsC1Map IsC1Field)
open Optical.HessianProjection (field_differentiable)

/-! ### Derivatives of scalars at a point -/

section Scalars

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {p : M}

/-- The product rule for scalars with values in a commutative algebra. -/
theorem product_deriv {R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] {f w : M → R}
    (hf : MDifferentiableAt I 𝓘(ℝ,R) f p) (hw : MDifferentiableAt I 𝓘(ℝ,R) w p)
    (v : TangentSpace I p) : mvfderiv I (fun q => f q * w q) p v =
      f p * mvfderiv I w p v + w p * mvfderiv I f p v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.mul hw.hasMFDerivAt).mfderiv v

/-- The chain rule for a function of one real scalar. -/
theorem chain_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : ℝ → F} {φ' : F}
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f p) (hφ : HasDerivAt φ φ' (f p)) :
    MDifferentiableAt I 𝓘(ℝ,F) (fun q => φ (f q)) p ∧ ∀ v : TangentSpace I p,
      mvfderiv I (fun q => φ (f q)) p v = mvfderiv I f p v • φ' := by
  have h := hφ.hasFDerivAt.hasMFDerivAt.comp p hf.hasMFDerivAt
  exact ⟨h.mdifferentiableAt,fun v => DFunLike.congr_fun h.mfderiv v⟩

/-- `d(log f) = f⁻¹ df` and `d(f⁻¹) = -f⁻¹ d(log f)`. -/
theorem reciprocal_deriv {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f p) (h₀ : f p ≠ 0) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => (f q)⁻¹) p ∧ ∀ v : TangentSpace I p,
      mvfderiv I (fun q => Real.log (f q)) p v = (f p)⁻¹ * mvfderiv I f p v ∧
      mvfderiv I (fun q => (f q)⁻¹) p v =
        -((f p)⁻¹ * mvfderiv I (fun q => Real.log (f q)) p v) := by
  have h₁ := chain_deriv hf (Real.hasDerivAt_log h₀)
  have h₂ := chain_deriv hf (hasDerivAt_inv h₀)
  refine ⟨h₂.1,fun v => ⟨by rw [h₁.2,smul_eq_mul,mul_comm],?_⟩⟩
  rw [h₂.2,h₁.2,smul_eq_mul,smul_eq_mul]
  field_simp

end Scalars

/-! ### C¹ scalars up to the caps -/

section Regular

variable {E H M G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup G]
    [NormedSpace ℝ G]

/-- A C¹ function of a C¹ scalar is C¹ up to the caps. -/
theorem c1_comp {f : M → ℝ} (hf : IsC1Map I f) {φ : ℝ → G} {O : Set ℝ} (hO : IsOpen O)
    (hφ : ContDiffOn ℝ 1 φ O) (h : ∀ p, f p ∈ O) : IsC1Map I fun p => φ (f p) := by
  intro p a ha
  obtain ⟨F,U,D⟩ := hf p a ha
  exact ⟨φ ∘ F,U ∩ F ⁻¹' O,D.regular.continuousOn.isOpen_inter_preimage D.isOpen hO,
    ⟨D.mem,by rw [mem_preimage,D.agrees p ha D.mem]; exact h p⟩,
    hφ.comp (D.regular.mono inter_subset_left) fun y hy => hy.2,
    fun z hz hu => congrArg φ (D.agrees z hz hu.1)⟩

/-- Both parts of the section `zY` are C¹ for a complex C¹ scalar `z` and a C¹ field `Y`. -/
theorem c1_scaled {z : M → ℂ} (hz : IsC1Map I z) {Y : ∀ p : M, TangentSpace I p}
    (hY : IsC1Field I Y) : IsC1Field I (fun p => (z p).re • Y p) ∧
      IsC1Field I (fun p => (z p).im • Y p) :=
  ⟨hY.smul (hz.linear Complex.reCLM),hY.smul (hz.linear Complex.imCLM)⟩

end Regular

/-! ### The divergence of the generator -/

section Generator

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t u : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V (P r)] {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u)
    (ho : h.Optical) (p : M)

include ho

/-- `Div L = τ + L(log b)`, the trace over the tangent space of the level and the null pair. -/
theorem generator_divergence : Current.divergence h.metric.toSmoothMetric h.L p =
    h.tau p + mvfderiv I (fun q => Real.log (h.b q)) p (h.L p) := by
  letI := tangent_finite I p
  obtain ⟨e,he⟩ := (h.screen_valid p).ortho
  let D := h.der h.L p
  have hN := h.derivative_null p (h.N p)
  have hT := h.derivative_null p (h.T p)
  have hs : D (h.T p) + D (h.N p) =
      mvfderiv I (fun q => Real.log (h.b q)) p (h.L p) • h.L p := by
    rw [← h.L_geodesic ho p,← map_add]
    rfl
  have hu : g p (h.L p) (h.N p) = 1 := by
    rw [NullSetting.L,map_add,add_apply,h.N_perp,h.N_unit,zero_add]
  have h₁ := congrArg (fun v => g p v (h.N p)) hs
  simp only [map_add,map_smul,add_apply,smul_apply,hu,smul_eq_mul,mul_one] at h₁
  have h₂ (v : TangentSpace I p) (hv : g p (D v) (h.L p) = 0) :
      g p (D v) (h.T p) = -g p (D v) (h.N p) := by
    rw [NullSetting.L,map_add] at hv
    linarith
  have ht : Current.divergence h.metric.toSmoothMetric h.L p =
      -g p (D (h.T p)) (h.T p) + g p (D (h.N p)) (h.N p) + ∑ i, g p (D (e i)) (e i) :=
    (h.screen_valid p).signed_trace he D.toLinearMap
  rw [ht,h.tau_sum p he,h₂ _ hT]
  change - -g p (D (h.T p)) (h.N p) + g p (D (h.N p)) (h.N p) + _ = _
  rw [neg_neg,h₁,add_comm]

/-- `Div (aL) = aτ` and `□u = -aτ` with `a = b⁻¹` and `□u = Div (grad u)`. -/
theorem wave_identities :
    Current.divergence h.metric.toSmoothMetric (fun q => (h.b q)⁻¹ • h.L q) p =
      (h.b p)⁻¹ * h.tau p ∧
    h.metric.toSmoothMetric.wave u p = -((h.b p)⁻¹ * h.tau p) := by
  have hL := field_differentiable h.smooth_L p
  obtain ⟨h₁,h₂⟩ := reciprocal_deriv (h.smooth_b.mdifferentiable p) (h.b_pos p).ne'
  have h₃ : Current.divergence h.metric.toSmoothMetric (fun q => (h.b q)⁻¹ • h.L q) p =
      (h.b p)⁻¹ * h.tau p := by
    rw [Optical.HessianProjection.divergence_smul _ h₁ hL,generator_divergence h ho,(h₂ _).2]
    ring
  refine ⟨h₃,?_⟩
  have he : gradient I g u = fun q => (-(h.b q)⁻¹) • h.L q := funext (h.optical_gradient ho)
  have h₄ : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun q => -(h.b q)⁻¹) p := h₁.neg
  have h₅ (v : TangentSpace I p) : mvfderiv I (fun q => -(h.b q)⁻¹) p v =
      -mvfderiv I (fun q => (h.b q)⁻¹) p v := by
    have h : mvfderiv I (-fun q => (h.b q)⁻¹) p = -mvfderiv I (fun q => (h.b q)⁻¹) p :=
      mvfderiv_neg
    exact DFunLike.congr_fun h v
  rw [SmoothMetric.wave,he,Optical.HessianProjection.divergence_smul _ h₄ hL,
    generator_divergence h ho,h₅,(h₂ _).2]
  ring

end Generator

end Curvature.Aggregation.OrientedGram
