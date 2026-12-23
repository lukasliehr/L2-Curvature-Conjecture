import Curvature.Aggregation.AssembledError.Record
import Curvature.Aggregation.AssembledError.Reflection
import Curvature.Aggregation.AssembledError.Theorem

/-!
# The two signed errors on annular tests

Corollary `st:active-error:assembled:half-waves`. Let `w = u₋ = -u₊(·,-ω)` have the assembly input
with constants `K,η`. For annular f put `S_σ f = ∫ e^{iλu_σ} f dξ`. With C the constant of
`st:active-error:assembled:theorem` and `dV = n dt dμ_t` the classical errors satisfy
`‖□S_σ f‖ ≤ Cη‖λf‖` and `‖□S_σ f‖ + ‖d□S_σ f‖ ≤ 2Cη‖λ²f‖`. For the minus sign use the proposition
with `h = λf`, for the plus sign with `h = λg`, `g(ξ) = conj f(-ξ)`. Only the values of the two
phases on the closed slab enter. A pair of signed phases on `[0,S] × ℝ³` supplies the phase of the
assembly input, and the estimates then give an error record.
-/

open Filter Manifold MeasureTheory Set IsManifold Module
open scoped Curvature.Optical.Slab ComplexConjugate ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Space Sphere)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff)
open Optical.NormalData (Sign minus plus signs)
open Optical.PhaseSlab (OpticalSlab flatVolume slabVolume)
open Optical.SlabCalculus (box)
open Strichartz (Annular inversePower radialPower radialPower_radialPower spectralNorm)

/-- `λ⁻¹(λf) = f` almost everywhere. -/
theorem inverse_radial (f : Space → ℂ) : inversePower 1 (radialPower 1 f) =ᵐ[volume] f := by
  filter_upwards [Measure.ae_ne volume (0 : Space)] with ξ hξ
  have h : (‖ξ‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  rw [inversePower,radialPower,pow_one,inv_mul_cancel_left₀ h]

theorem spectral_double (f : Space → ℂ) :
    spectralNorm (radialPower 1 (radialPower 1 f)) = spectralNorm (radialPower 2 f) := by
  rw [radialPower_radialPower]

section General

variable {S : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ,Space) ∞ M]

omit [TopologicalSpace M] [ChartedSpace Space M] [IsManifold 𝓘(ℝ,Space) ∞ M] in
/-- The half-wave at a point depends only on the values of the phase at this point. -/
theorem halfWave_values {u v : ℝ × M × Sphere → ℝ} {p : ℝ × M}
    (h : ∀ θ, u (p.1,p.2,θ) = v (p.1,p.2,θ)) (f : Space → ℂ) : halfWave u f p = halfWave v f p := by
  rw [halfWave_operator,halfWave_operator]
  exact congrArg (fun φ => Spectral.synthesis φ _ f) (funext h)

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- `dV ≤ dV₀` since `n ≤ 1`. -/
theorem slabVolume_le {J : Time.Domain} (D : NormalSlab J Space M)
    (h : ∀ t ∈ J.carrier, ∀ x, D.n (t,x) ≤ 1) : slabVolume D ≤ flatVolume D := by
  refine (withDensity_mono (g := 1) ((flatVolume_ae D).mono fun p hp => ?_)).trans_eq
    withDensity_one
  exact ENNReal.ofReal_le_one.mpr (h p.1 hp.1 p.2)

variable {Q : OpticalSlab S M} {K η : ℝ} (I : FullFrequencyInput Q K η) {f g : Space → ℂ}
include I

/-- The bounds of the proposition for a function with the lengths of the error of `S_w g`. -/
theorem transfer_errors (hg : Annular g) {F : ℝ × M → ℂ}
    (h₁ : ∀ p : ℝ × M, p.1 ∈ Icc 0 S → ‖F p‖ = ‖waveError Q.slab Q.phase.u g p‖)
    (h₂ : ∀ p : ℝ × M, p.1 ∈ Icc 0 S →
      covLength Q.slab p (diff (E := Space) (Time.Domain.closedInterval Q.pos) F p) =
        covLength Q.slab p (diff (E := Space) (Time.Domain.closedInterval Q.pos)
          (waveError Q.slab Q.phase.u g) p)) :
    eLpNorm F 2 (slabVolume Q.slab) ≤
        ENNReal.ofReal (errorConstant K * η) * spectralNorm (radialPower 1 g) ∧
      eLpNorm F 2 (slabVolume Q.slab) + eLpNorm (fun p => covLength Q.slab p
        (diff (E := Space) (Time.Domain.closedInterval Q.pos) F p)) 2 (slabVolume Q.slab) ≤
          ENNReal.ofReal (2 * errorConstant K * η) * spectralNorm (radialPower 2 g) := by
  have h₃ : annularError Q (radialPower 1 g) = waveError Q.slab Q.phase.u g :=
    waveError_congr _ (inverse_radial g)
  obtain ⟨h₄,h₅,h₆⟩ := uniform_error (weighted_annular hg 1) I
  rw [h₃] at h₄ h₅ h₆
  rw [spectral_double] at h₅ h₆
  have hv := slabVolume_le Q.slab fun t ht x => (I.lapse t ht x).2
  have hs := flatVolume_ae Q.slab
  have h₇ : eLpNorm F 2 (slabVolume Q.slab) ≤
      eLpNorm (waveError Q.slab Q.phase.u g) 2 (flatVolume Q.slab) :=
    (eLpNorm_mono_measure F hv).trans_eq
      (eLpNorm_congr_norm_ae (hs.mono fun p hp => h₁ p hp.1))
  have h₈ := (eLpNorm_mono_measure (fun p => covLength Q.slab p
    (diff (E := Space) (Time.Domain.closedInterval Q.pos) F p)) hv).trans_eq
      (eLpNorm_congr_ae (p := 2) (hs.mono fun p hp => h₂ p hp.1))
  refine ⟨h₇.trans h₄,(add_le_add (h₇.trans h₅) (h₈.trans h₆)).trans_eq ?_⟩
  have h₉ : ENNReal.ofReal (2 * errorConstant K * η) =
      2 * ENNReal.ofReal (errorConstant K * η) := by
    rw [mul_assoc,ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
  rw [← two_mul,h₉,mul_assoc]

/-- Corollary `st:active-error:assembled:half-waves`. The phase of the assembly input is
`w = u₋ = -u₊(·,-ω)` on the closed slab, and C is the constant of the proposition. -/
theorem half_wave_errors {u : Sign → ℝ × M × Sphere → ℝ}
    (hw : ∀ p : ℝ × M, p.1 ∈ Icc 0 S → ∀ θ, Q.phase.u (p.1,p.2,θ) = u minus (p.1,p.2,θ))
    (hr : ∀ p : ℝ × M, p.1 ∈ Icc 0 S → ∀ θ, u minus (p.1,p.2,θ) = -u plus (p.1,p.2,-θ))
    (hf : Annular f) (σ : Sign) :
    eLpNorm (waveError Q.slab (u σ) f) 2 (slabVolume Q.slab) ≤
        ENNReal.ofReal (errorConstant K * η) * spectralNorm (radialPower 1 f) ∧
      eLpNorm (waveError Q.slab (u σ) f) 2 (slabVolume Q.slab) +
        eLpNorm (fun p => covLength Q.slab p (diff (E := Space) (Time.Domain.closedInterval Q.pos)
          (waveError Q.slab (u σ) f) p)) 2 (slabVolume Q.slab) ≤
            ENNReal.ofReal (2 * errorConstant K * η) * spectralNorm (radialPower 2 f) := by
  have hu := phase_param Q.phase
  rcases signs σ with rfl | rfl
  · have hg := reflected_annular hf
    have h₁ : ∀ p : ℝ × M, p.1 ∈ Icc 0 S → waveError Q.slab (u plus) f p =
        conj (waveError Q.slab Q.phase.u (reflected f) p) := fun p hp =>
      (box_congr Q.slab (fun q hq => halfWave_reflect
        (fun θ => (hw q hq θ).trans (hr q hq θ)) f) hp).trans
        (box_conj Q.slab (halfWave_regular hu hg 2) hp)
    have h₂ := transfer_errors I hg (F := waveError Q.slab (u plus) f)
      (fun p hp => by rw [h₁ p hp,RCLike.norm_conj]) fun p hp => by
        rw [diff_congr h₁ hp,diff_conj (waveError_regular hu Q.slab hg 1) hp,covLength_conj hp]
    rwa [reflected_norm hf,reflected_norm hf] at h₂
  · have h₁ : ∀ p : ℝ × M, p.1 ∈ Icc 0 S → waveError Q.slab (u minus) f p =
        waveError Q.slab Q.phase.u f p := fun p hp =>
      box_congr Q.slab (fun q hq => halfWave_values (fun θ => (hw q hq θ).symm) f) hp
    exact transfer_errors I hf (fun p hp => by rw [h₁ p hp]) fun p hp => by
      rw [diff_congr h₁ hp]

end General

namespace PhaseProduct

variable {S : ℝ} (P : PhaseProduct S) {K η : ℝ} {f : Space → ℂ}

theorem grad_ne_zero (σ : Sign) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    P.slab.grad p (fun q => P.u σ (q.1,q.2,θ)) ≠ 0 := fun h => by
  refine P.regular σ p hp θ (ContinuousLinearMap.ext fun v => ?_)
  have h₁ : P.slab.slice p (P.slab.grad p fun q => P.u σ (q.1,q.2,θ)) v =
      mvfderiv 𝓘(ℝ,Space) (fun x => P.u σ (p.1,x,θ)) p.2 v := P.slab.grad_pair hp _ v
  rw [h,map_zero,zero_apply,mvfderiv,mfderiv_eq_fderiv] at h₁
  exact h₁.symm

/-- The minus phase satisfies `Tu = |∇u| > 0` at every angle. -/
def minusPhase : PositivePhase P.slab ChartPlane (univ : Set Sphere) where
  isOpen := isOpen_univ
  u := P.u minus
  smooth χ hχ ψ hψ t ht x hx θ hθ :=
    Optical.Slab.product_iff.mp (P.smooth minus) χ hχ ψ hψ t ht x hx θ hθ.1
  equation p hp θ _ := by
    rw [P.equation minus p hp θ]
    change -(-1:ℝ) * _ = _
    rw [neg_neg,one_mul]
  positive p hp θ _ := by
    rw [P.equation minus p hp θ]
    change 0 < -(-1:ℝ) * _
    rw [neg_neg,one_mul]
    exact Real.sqrt_pos.mpr ((P.slab.riemannian p.1 hp).positive p.2 _ (P.grad_ne_zero minus hp θ))

/-- The normal product with its minus phase. -/
def minusSlab : OpticalSlab S Space := ⟨P.pos,P.slab,P.minusPhase⟩

variable (I : FullFrequencyInput P.minusSlab K η)
    (hr : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → ∀ θ,
      P.u minus (p.1,p.2,θ) = -P.u plus (p.1,p.2,-θ))
include I hr

/-- Corollary `st:active-error:assembled:half-waves` for the errors of a signed phase pair on
`[0,S] × ℝ³`. -/
theorem half_wave_bounds (hf : Annular f) (σ : Sign) :
    eLpNorm (P.error σ f) 2 (slabVolume P.slab) ≤
        ENNReal.ofReal (errorConstant K * η) * spectralNorm (radialPower 1 f) ∧
      eLpNorm (P.error σ f) 2 (slabVolume P.slab) +
        eLpNorm (fun p => covLength P.slab p (P.errorDiff σ f p)) 2 (slabVolume P.slab) ≤
          ENNReal.ofReal (2 * errorConstant K * η) * spectralNorm (radialPower 2 f) :=
  half_wave_errors I (u := P.u) (fun _ _ _ => rfl) hr hf σ

/-- The estimates give an error record with `K_R = max(1,2C)`. -/
theorem record_of_input : ErrorRecord P (max 1 (2 * errorConstant K)) η := by
  have hη := I.eta.1
  have hC : 0 ≤ errorConstant K := by
    have h₁ : 0 ≤ splitConstant K :=
      mul_nonneg I.constant (add_nonneg ownConstant_nonneg zero_le_two)
    have h₂ : (0:ℝ) < 1-1/64 := by norm_num
    exact add_nonneg (mul_nonneg I.constant ownConstant_nonneg)
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) h₁) h₂.le)
  refine .of_bounds (le_max_left _ _) hη (fun σ f hf => ?_) fun σ f hf => ?_
  · refine (P.half_wave_bounds I hr hf σ).1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ hη.le)) _)
    exact (by linarith : errorConstant K ≤ 2 * errorConstant K).trans (le_max_right _ _)
  · exact (P.half_wave_bounds I hr hf σ).2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le)) _)

end PhaseProduct

end Curvature.Aggregation.AssembledError
