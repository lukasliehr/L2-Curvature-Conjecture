import Curvature.Aggregation.AssembledError.SymbolSections

/-!
# Outputs of tensor amplitudes

For `st:active-error:assembled:theorem`. The length of the output of an admissible amplitude is
measurable for `dV₀ = dt dμ_t`, its norm is subadditive in the datum, and if a length is the
Euclidean length of two others with a common bound, then its norm is at most `√2` times this bound.
The covariant tensor of rank one of a complex covector commutes with the synthesis.
-/

open Filter Manifold MeasureTheory Set IsManifold Module
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Space Sphere)
open Optical.AngularGeometry
open Optical.PhaseSlab (flatVolume flatVolume_restrict size size_add size_nonneg space
  space_measurable)
open Spectral (field integrand integrand_apply integrand_origin synthesis synthesis_congr
  synthesis_data)
open TensorCoarea (LevelSlab TensorSection ofPhase)
open TransportCap (exists_frame)

section Norms

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {F G K : Y → ℝ}

theorem norm_triangle_ae (h : ∀ᵐ y ∂μ, |F y| ≤ G y + K y) (hG : AEMeasurable G μ)
    (hK : AEMeasurable K μ) : eLpNorm F 2 μ ≤ eLpNorm G 2 μ + eLpNorm K 2 μ :=
  (eLpNorm_mono_ae_real (g := G + K) h).trans
    (eLpNorm_add_le hG.aestronglyMeasurable hK.aestronglyMeasurable one_le_two)

/-- The norm of a Euclidean length of two functions with a common bound. -/
theorem norm_pythagoras (h : ∀ᵐ y ∂μ, F y ^ 2 = G y ^ 2 + K y ^ 2) (hG : AEMeasurable G μ)
    {B : ℝ≥0∞} (h₁ : eLpNorm G 2 μ ≤ B) (h₂ : eLpNorm K 2 μ ≤ B) :
    eLpNorm F 2 μ ≤ ENNReal.ofReal (√2) * B := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.mp ?_
  have h₃ (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]
  have h₄ : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂μ = ∫⁻ y, ‖G y‖ₑ ^ 2 ∂μ + ∫⁻ y, ‖K y‖ₑ ^ 2 ∂μ := by
    rw [← lintegral_add_left' (hG.enorm.pow_const 2)]
    refine lintegral_congr_ae (h.mono fun y hy => ?_)
    simp only [h₃]
    rw [hy,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have h₅ : ENNReal.ofReal (√2) ^ 2 = 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]
    norm_num
  change eLpNorm F 2 μ ^ 2 ≤ (ENNReal.ofReal (√2) * B) ^ 2
  rw [LevelSlab.norm_square,h₄,← LevelSlab.norm_square,← LevelSlab.norm_square,mul_pow,h₅,two_mul]
  exact add_le_add (pow_le_pow_left' h₁ 2) (pow_le_pow_left' h₂ 2)

end Norms

section Covector

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The tensor of a synthesis of covectors is the synthesis of the tensors. -/
theorem covTensor_synthesis (φ : Sphere → ℝ) (a : Sphere → G →L[ℝ] ℂ) (h : Space → ℂ) :
    covTensor (synthesis φ a h) = synthesis φ (fun θ => covTensor (a θ)) h := by
  have h₁ := (continuousMultilinearCurryFin1 ℝ G ℂ).symm.toContinuousLinearEquiv.integral_comp_comm
    (μ := volume) (integrand φ a h)
  refine Eq.trans h₁.symm (integral_congr_ae (.of_forall fun ξ => ?_))
  change covTensor (integrand φ a h ξ) = integrand φ (fun θ => covTensor (a θ)) h ξ
  by_cases hξ : ξ = 0
  · rw [hξ,integrand_origin,integrand_origin]
    exact map_zero (continuousMultilinearCurryFin1 ℝ G ℂ).symm
  · rw [integrand_apply _ _ _ hξ,integrand_apply _ _ _ hξ]
    rfl

end Covector

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [MeasurableSpace E]
    [BorelSpace E] {D : NormalSlab J E M} {r : ℕ}
    (P : PositivePhase D ChartPlane (univ : Set Sphere))
    {a : ℝ × M → Sphere → (ℝ × E) [×r]→L[ℝ] ℂ} (ha : TensorSection D univ a) {h g : Space → ℂ}
    (h₁ : Integrable h volume) (h₂ : MemLp (fun ξ : Space => ‖ξ‖ • h ξ) 2 volume)

variable (D) in
/-- The measure `dV₀` is carried by the slab. -/
theorem flatVolume_ae : ∀ᵐ p ∂flatVolume D, p ∈ space J M := by
  have h := ae_restrict_mem (μ := flatVolume D) (space_measurable (J := J) (M := M))
  rwa [flatVolume_restrict D] at h

include ha h₁ h₂

/-- The length of the output is measurable. -/
theorem output_measurable :
    AEMeasurable (fun p => size D p (field P a h p)) (flatVolume D) := by
  obtain ⟨e⟩ := exists_frame D
  obtain ⟨g,d,he,-⟩ := exists_moment h₁ h₂
  have h₃ := ((ha.fixed e).synthesis_measurable (ofPhase P) .univ d).norm
  rw [← flatVolume_restrict D]
  refine aemeasurable_restrict_of_measurable_subtype space_measurable
    ((congrArg Measurable (funext fun p => ?_)).mp h₃)
  have h₄ : field P a h p.1 = field P a g p.1 := synthesis_congr _ _ he
  rw [h₄,← TensorCoarea.frameMap_norm e p.2.1,ha.frame_field P e .univ d p.2.1 p.1.2]

/-- The norm of the output is subadditive in the datum. -/
theorem output_add (h₃ : Integrable g volume)
    (h₄ : MemLp (fun ξ : Space => ‖ξ‖ • g ξ) 2 volume) :
    eLpNorm (fun p => size D p (field P a (h + g) p)) 2 (flatVolume D) ≤
      eLpNorm (fun p => size D p (field P a h p)) 2 (flatVolume D) +
        eLpNorm (fun p => size D p (field P a g p)) 2 (flatVolume D) := by
  refine norm_triangle_ae ((flatVolume_ae D).mono fun p hp => ?_) (output_measurable P ha h₁ h₂)
    (output_measurable P ha h₃ h₄)
  have h₅ (f : Space → ℂ) (hf : Integrable f volume)
      (hf' : MemLp (fun ξ : Space => ‖ξ‖ • f ξ) 2 volume) :
      Integrable (integrand (fun θ => P.u (p.1,p.2,θ)) (a p) f) volume := by
    obtain ⟨k,d,he,-⟩ := exists_moment hf hf'
    exact (ha.integrable P .univ d hp.1 p.2).congr (integrand_class _ _ he).symm
  have h₆ : field P a (h + g) p = field P a h p + field P a g p := by
    have h₇ := synthesis_data (h₅ h h₁ h₂) (h₅ g h₃ h₄) 1 1
    simp only [one_smul] at h₇
    exact h₇
  rw [abs_of_nonneg (size_nonneg D _),h₆]
  exact size_add D _ _

end Curvature.Aggregation.AssembledError
