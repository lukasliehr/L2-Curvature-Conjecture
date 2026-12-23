import Curvature.Aggregation.PhaseTransport.Slots
import Curvature.Aggregation.PhaseTransport.Derivative

/-!
# The transport equation of a cap amplitude

Lemma `st:aggregation:phase`, continuity and the first equation. On the closed slab the rate `V`
is a sum of two tensor integrals with jointly smooth kernels, namely the covariant derivative of
the kernel of `U` along `n L_ν` and the derivative of the phase with the datum `|ξ|h`. This gives
the continuity up to the caps. At interior times the same sum is the covariant derivative of `U`.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.PhaseTransport

open Spectral
open Angular (Space Sphere ChartPlane)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.AngularGeometry.PositivePhase
open Optical.ClosedData (coords)
open Optical.Slab (side coord)
open Chart (Lin slotAction slotAction_apply)
open Function (update)

section Scalars

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : Sphere → ℝ} {a : Sphere → V}
    {h : Space → ℂ}

theorem synthesis_smul (c : ℂ) :
    synthesis φ (fun θ => c • a θ) h = c • synthesis φ a h := by
  rw [synthesis,synthesis,← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp only [hξ,integrand_origin,smul_zero]
  · simp only [integrand_apply _ _ _ hξ]
    exact smul_comm _ _ _

theorem synthesis_datum (c : ℂ) :
    synthesis φ a (fun ξ => c * h ξ) = c • synthesis φ a h := by
  rw [synthesis,synthesis,← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp only [hξ,integrand_origin,smul_zero]
  · simp only [integrand_apply _ _ _ hξ,smul_smul]
    congr 1
    ring

theorem cx_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℕ} (c : ℝ)
    (T : W [×r]→L[ℝ] ℝ) : cx (c • T) = (c : ℂ) • cx T := by
  ext m
  exact Complex.ofReal_mul c (T m)

end Scalars

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} {P : PositivePhase D ChartPlane (univ : Set Sphere)} {r : ℕ}
    {Λ : ℝ} {ν : Sphere} {G : ℝ × M → Sphere → ℝ} {p : ℝ × M} {χ : OpenPartialHomeomorph M E}
    {Q : Set Space} {h : Space → ℂ}

variable (P Λ ν G) in
/-- The kernel of the derivative along `n L_ν`. -/
def flowKernel (p : ℝ × M) (θ : Sphere) : (ℝ × E) [×r]→L[ℝ] ℝ :=
  D.covT p (fun q => kernel P Λ ν G q θ) (D.n p • P.L p ν)

variable (P Λ ν G) in
/-- The kernel from the derivative of the phase along `n L_ν`. -/
def phaseKernel (p : ℝ × M) (θ : Sphere) : (ℝ × E) [×r]→L[ℝ] ℝ :=
  diff J (P.phase θ) p (D.n p • P.L p ν) • kernel P Λ ν G p θ

theorem joint_generator : P.JointVector fun p _ => D.n p • P.L p ν :=
  vector_smul joint_lapse (joint_constant (P.smooth_L (mem_univ ν)))

theorem joint_flow (hG : P.JointFunction G) : P.JointTensor (flowKernel (r := r) P Λ ν G) :=
  joint_covT (joint_kernel P Λ ν hG) joint_generator

theorem joint_phaseKernel (hG : P.JointFunction G) :
    P.JointTensor (phaseKernel (r := r) P Λ ν G) :=
  tensor_smul (Dispersive.Rays.joint_diff joint_phase joint_generator) (joint_kernel P Λ ν hG)

variable (hΛ : 0 < Λ) (hG : P.JointFunction G) (d : Datum Q h) (hQ : Support Q)
include hG

/-- The combined remainder is a continuous function of the angle. -/
theorem remainder_continuous (hp : p.1 ∈ J.carrier) :
    Continuous (remainder (r := r) P Λ ν G p) := by
  have h1 := tensor_fibre (joint_flow (r := r) (Λ := Λ) (ν := ν) hG) hp
  have h2 := tensor_fibre (joint_kernel (r := r) P Λ ν hG) hp
  have h3 := tensor_fibre (joint_kernel (r := r) P Λ ν
    (Dispersive.Rays.joint_diff hG Dispersive.Rays.joint_L)) hp
  have h4 := (h1.sub ((slotAction (E := ℝ × E) r
    (metricAdjoint D p (transportEnd P ν p))).continuous.comp h2)).sub (h3.const_smul (D.n p))
  refine h4.congr fun θ => ?_
  have h5 := covT_transport (r := r) Λ ν hG hp θ
  change flowKernel P Λ ν G p θ - slotAction (E := ℝ × E) r
    (metricAdjoint D p (transportEnd P ν p)) (kernel P Λ ν G p θ) - D.n p • kernel P Λ ν
      (fun p θ => diff J (fun q => G q θ) p (P.L p θ)) p θ = remainder P Λ ν G p θ
  rw [flowKernel,h5]
  abel

include hΛ d hQ

/-- The rate as the sum of the two integrals of the derivative of the kernel and of the phase. -/
theorem rate_eq (hp : p.1 ∈ J.carrier) : rate (r := r) P Λ ν G h p =
    field P (fun p θ => cx (flowKernel P Λ ν G p θ)) h p +
      Complex.I • field P (fun p θ => cx (phaseKernel P Λ ν G p θ)) (radiusMul h) p := by
  let φ : Sphere → ℝ := fun θ => P.u (p.1,p.2,θ)
  set B := metricAdjoint D p (transportEnd P ν p)
  have hK := tensor_fibre (joint_kernel (r := r) P Λ ν hG) hp
  have hK' := tensor_fibre (joint_kernel (r := r) P Λ ν
    (Dispersive.Rays.joint_diff hG Dispersive.Rays.joint_L)) hp
  have h1 : Continuous fun θ => slotSum B (cx (kernel (r := r) P Λ ν G p θ)) := by
    have h2 : Continuous fun θ => slotL B (cx (kernel (r := r) P Λ ν G p θ)) :=
      (slotL B).continuous.comp (cx.continuous.comp hK)
    simpa only [slotL_apply] using h2
  have h2 : Continuous fun θ => (D.n p : ℂ) • cx (kernel (r := r) P Λ ν
      (fun p θ => diff J (fun q => G q θ) p (P.L p θ)) p θ) :=
    Continuous.const_smul (g := fun θ => cx (kernel (r := r) P Λ ν
      (fun p θ => diff J (fun q => G q θ) p (P.L p θ)) p θ)) (cx.continuous.comp hK') (D.n p : ℂ)
  have h3 : Continuous fun θ => cx (remainder (r := r) P Λ ν G p θ) :=
    cx.continuous.comp (remainder_continuous hG hp)
  have h4 : ∀ θ, cx (flowKernel (r := r) P Λ ν G p θ) =
      slotSum B (cx (kernel P Λ ν G p θ)) + (D.n p : ℂ) • cx (kernel P Λ ν
        (fun p θ => diff J (fun q => G q θ) p (P.L p θ)) p θ) + cx (remainder P Λ ν G p θ) :=
    fun θ => by
    rw [flowKernel,covT_transport Λ ν hG hp θ,map_add,map_add,slotSum_cx,cx_smul]
  have h5 : slotSum B (field P (fun p θ => cx (kernel (r := r) P Λ ν G p θ)) h p) =
      synthesis φ (fun θ => slotSum B (cx (kernel P Λ ν G p θ))) h := by
    have h6 : slotL B (synthesis φ (fun θ => cx (kernel (r := r) P Λ ν G p θ)) h) =
        synthesis φ (fun θ => slotL B (cx (kernel P Λ ν G p θ))) h :=
      synthesis_map (slotL B) (fibre_integrable P d hQ (cx.continuous.comp hK) hp)
    simp only [slotL_apply] at h6
    exact h6
  have h6 : field P (fun p θ => cx (flowKernel (r := r) P Λ ν G p θ)) h p =
      slotSum B (wave P Λ ν G h p) + (D.n p : ℂ) •
        wave P Λ ν (fun p θ => diff J (fun q => G q θ) p (P.L p θ)) h p +
          field P (fun p θ => cx (remainder P Λ ν G p θ)) h p := by
    change synthesis φ (fun θ => cx (flowKernel (r := r) P Λ ν G p θ)) h = _
    simp only [h4]
    refine (synthesis_add (a := fun θ => slotSum B (cx (kernel (r := r) P Λ ν G p θ)) +
      (D.n p : ℂ) • cx (kernel P Λ ν (fun p θ => diff J (fun q => G q θ) p (P.L p θ)) p θ))
        (fibre_integrable P d hQ (h1.add h2) hp) (fibre_integrable P d hQ h3 hp)).trans ?_
    rw [synthesis_add (fibre_integrable P d hQ h1 hp) (fibre_integrable P d hQ h2 hp),
      synthesis_smul,← h5]
    rfl
  have h7 : ∀ θ, cx (phaseKernel (r := r) P Λ ν G p θ) = ((D.n p : ℂ) / 2 * (Λ : ℂ)⁻¹) •
      cx (kernel P Λ ν (fun p θ => G p θ * (P.b p θ)⁻¹ *
        D.metric p (normalIncrement P Λ θ ν p) (normalIncrement P Λ θ ν p)) p θ) := fun θ => by
    ext m
    change ((diff J (P.phase θ) p (D.n p • P.L p ν) * (G p θ * prodCov _ m) : ℝ) : ℂ) =
      (D.n p : ℂ) / 2 * (Λ : ℂ)⁻¹ * ((G p θ * (P.b p θ)⁻¹ *
        D.metric p (normalIncrement P Λ θ ν p) (normalIncrement P Λ θ ν p) * prodCov _ m : ℝ) : ℂ)
    rw [phase_transport Λ ν hp θ hΛ]
    push_cast
    ring
  have h8 : radialDatum Λ h = fun ξ => (Λ : ℂ)⁻¹ * radiusMul h ξ := funext fun ξ => by
    rw [radialDatum,radiusMul]
    push_cast
    ring
  have h9 : Complex.I • field P (fun p θ => cx (phaseKernel (r := r) P Λ ν G p θ))
      (radiusMul h) p = (Complex.I * (D.n p : ℂ) / 2) • wave P Λ ν (fun p θ => G p θ *
        (P.b p θ)⁻¹ * D.metric p (normalIncrement P Λ θ ν p) (normalIncrement P Λ θ ν p))
          (radialDatum Λ h) p := by
    change Complex.I • synthesis φ (fun θ => cx (phaseKernel (r := r) P Λ ν G p θ))
      (radiusMul h) = (Complex.I * (D.n p : ℂ) / 2) • synthesis φ (fun θ => cx (kernel P Λ ν
        (fun p θ => G p θ * (P.b p θ)⁻¹ * D.metric p (normalIncrement P Λ θ ν p)
          (normalIncrement P Λ θ ν p)) p θ)) (radialDatum Λ h)
    simp only [h7]
    rw [synthesis_smul,h8,synthesis_datum,smul_smul,smul_smul]
    congr 1
    ring
  rw [h9,h6,rate,source]
  abel

/-- `U` and `V` are continuous on the closed slab, in the components of every chart. -/
theorem wave_continuousOn (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContinuousOn (repC χ (wave (r := r) P Λ ν G h)) (region J χ) ∧
      ContinuousOn (repC χ (rate (r := r) P Λ ν G h)) (region J χ) := by
  refine ⟨field_continuousOn d hQ (joint_kernel P Λ ν hG) hχ,?_⟩
  refine ((field_continuousOn d hQ (joint_flow (r := r) (Λ := Λ) (ν := ν) hG) hχ).add
    ((field_continuousOn (d.radiusMul hQ) hQ (joint_phaseKernel (r := r) (Λ := Λ) (ν := ν) hG)
      hχ).const_smul Complex.I)).congr fun z hz => ?_
  rw [repC,rate_eq hΛ hG d hQ hz.1.1]
  rfl

/-- At interior times `U` is differentiable and `𝐃_{n L_ν}U = V`. -/
theorem wave_transport (hp : p.1 ∈ interior J.carrier) :
    DifferentiableAt ℝ (repC (preferred p) (wave (r := r) P Λ ν G h)) (coords (preferred p) p) ∧
      covC D p (wave (r := r) P Λ ν G h) (D.n p • P.L p ν) = rate P Λ ν G h p := by
  obtain ⟨h1,h2⟩ := field_derivative d hQ (joint_kernel (r := r) P Λ ν hG) hp
  refine ⟨h1,(h2 _).trans ?_⟩
  rw [rate_eq hΛ hG d hQ (interior_subset hp)]
  refine congrArg (_ + ·) ?_
  change _ = Complex.I • synthesis _ _ _
  rw [← synthesis_smul]
  refine congrArg (fun a => synthesis _ a (radiusMul h)) (funext fun θ => ?_)
  change (Complex.I * ((diff J (P.phase θ) p (D.n p • P.L p ν) : ℝ) : ℂ)) •
    cx (kernel P Λ ν G p θ) = Complex.I • cx (diff J (P.phase θ) p (D.n p • P.L p ν) •
      kernel P Λ ν G p θ)
  rw [mul_smul,cx_smul]

end Curvature.Aggregation.PhaseTransport
