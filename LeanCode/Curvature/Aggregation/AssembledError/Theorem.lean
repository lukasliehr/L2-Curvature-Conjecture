import Curvature.Aggregation.AssembledError.CovectorSplit

/-!
# Uniform error bounds on arbitrary compact annuli

Proposition `st:active-error:assembled:theorem`. For data h in `L²(dξ)` supported almost everywhere
in some `0 < δ ≤ λ ≤ L < ∞` put `Rh = □A₁(λ⁻¹h)`. Under the assembly input with constants `K,η`
the classical function `Rh` satisfies `‖Rh‖ ≤ Cη‖h‖`, `‖Rh‖ ≤ Cη‖λh‖` and `‖dRh‖ ≤ Cη‖λh‖` in
`L²(dV₀)`, with `C = KD + √2 M/(1-κ)`, `D = 2π√(2(1+κ/2))` and `M = K(D+2)`. The covector `dRh` is
measured in the observer norm.
-/

open Filter Manifold MeasureTheory Set IsManifold Module
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology Real
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.AssembledError

open Angular (ChartPlane Space Sphere)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab (diff)
open Optical.Lapse.FixedExterior (power_apply size_scalar symbol)
open Optical.PhaseSlab (OpticalSlab flatVolume size size_nonneg)
open Spectral (field integrand synthesis synthesis_map value)
open Strichartz (Annular inversePower inversePower_annular radialPower radialPower_inversePower
  spectralNorm)

/-- The class of data of the proposition, `L²(dξ)` data supported almost everywhere in some
`0 < δ ≤ λ ≤ L < ∞`. -/
theorem annular_iff {h : Space → ℂ} : Annular h ↔ MemLp h 2 volume ∧ ∃ δ L : ℝ, 0 < δ ∧ δ ≤ L ∧
    ∀ᵐ ξ, ξ ∉ {ξ : Space | δ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ L} → h ξ = 0 := by
  refine ⟨fun ⟨h₁,r₁,r₂,h₂,h₃,h₄⟩ => ⟨h₁,r₁,r₂,h₂,h₃.le,h₄⟩,
    fun ⟨h₁,δ,L,h₂,h₃,h₄⟩ => ⟨h₁,δ,L+1,h₂,by linarith,h₄.mono fun ξ hξ hn => ?_⟩⟩
  exact hξ fun h₅ => hn ⟨h₅.1,by linarith [h₅.2]⟩

/-- `λ(λ⁻¹h) = h` almost everywhere. -/
theorem radial_inverse (h : Space → ℂ) : radialPower 1 (inversePower 1 h) =ᵐ[volume] h := by
  have h₁ := radialPower_inversePower 1 0 h
  rw [add_zero] at h₁
  exact h₁.trans (.of_forall fun ξ => by rw [inversePower,pow_zero,inv_one,one_mul])

section Point

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ,Space) ∞ M] {D : NormalSlab J Space M}
    (P : PositivePhase D ChartPlane (univ : Set Sphere)) {p : ℝ × M} {h : Space → ℂ}

/-- The length of `T_{0,0}h` is the modulus of `A_c h`. -/
theorem symbol_scalar (hp : p.1 ∈ J.carrier) (hh : Integrable h volume) :
    size D p (field P (symbol D P.u (fun _ => 1) 0 0) h p) =
      ‖phaseOperator P.u (fun q => (boxAmplitude D P.u q : ℂ)) h p‖ := by
  have h₁ : Integrable (integrand (fun θ => P.u (p.1,p.2,θ))
      (symbol D P.u (fun _ => 1) 0 0 p) h) volume :=
    synthesis_integrable (param_continuous (phase_param P) hp) (symbol_continuous P hp 0 0) hh
  have h₂ := synthesis_map (value (![] : Fin 0 → ℝ × Space)) h₁
  rw [size_scalar hp]
  refine congrArg norm (Eq.trans h₂ (congrArg (fun a => synthesis (fun θ => P.u (p.1,p.2,θ)) a h)
    (funext fun θ => ?_)))
  rw [symbol_eq,pow_zero,mul_one,map_smul,Spectral.value_apply,power_apply,Finset.univ_eq_empty,
    Finset.prod_empty,Complex.ofReal_one,smul_eq_mul,mul_one]

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
/-- The length of a covector output is the length of the output of its tensor. -/
theorem covector_tensor (a : ℝ × M × Sphere → ℝ × Space →L[ℝ] ℂ) (h : Space → ℂ) (p : ℝ × M) :
    covLength D p (phaseOperator P.u a h p) =
      size D p (field P (fun p θ => covTensor (a (p.1,p.2,θ))) h p) :=
  congrArg (size D p) (covTensor_synthesis (fun θ => P.u (p.1,p.2,θ)) (fun θ => a (p.1,p.2,θ)) h)

end Point

variable {S : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ,Space) ∞ M]

/-- The classical function `Rh = □A₁(λ⁻¹h)`. -/
def annularError (Q : OpticalSlab S M) (h : Space → ℂ) : ℝ × M → ℂ :=
  waveError Q.slab Q.phase.u (inversePower 1 h)

/-- The covector output `A_{dc}h`. -/
def gradientOutput (Q : OpticalSlab S M) (h : Space → ℂ) : ℝ × M → ℝ × Space →L[ℝ] ℂ :=
  phaseOperator Q.phase.u (covectorAmplitude (Time.Domain.closedInterval Q.pos)
    (boxAmplitude Q.slab Q.phase.u)) h

/-- The covector output `A_{c du}h`. -/
def phaseOutput (Q : OpticalSlab S M) (h : Space → ℂ) : ℝ × M → ℝ × Space →L[ℝ] ℂ :=
  phaseOperator Q.phase.u (fun q => (boxAmplitude Q.slab Q.phase.u q : ℂ) •
    covectorAmplitude (Time.Domain.closedInterval Q.pos) Q.phase.u q) h

variable {Q : OpticalSlab S M} {h : Space → ℂ} (hh : Annular h)
include hh

/-- Step 1 of the proof, `Rh = iA_c h` and `dRh = iA_{dc}h - A_{c du}(λh)`. -/
theorem error_identity {p : ℝ × M} (hp : p.1 ∈ Icc 0 S) :
    annularError Q h p =
        Complex.I * phaseOperator Q.phase.u (fun q => (boxAmplitude Q.slab Q.phase.u q : ℂ)) h p ∧
      diff (E := Space) (Time.Domain.closedInterval Q.pos) (annularError Q h) p =
        Complex.I • gradientOutput Q h p - phaseOutput Q (radialPower 1 h) p := by
  have h₁ := classical_moment Q.slab (phase_param Q.phase) (phase_eikonal Q.phase)
    ((inversePower_annular hh 1).moment 3)
  have h₂ : annularError Q h = Optical.SlabCalculus.box Q.slab
      (phaseOperator Q.phase.u (fun _ => (1:ℂ)) (inversePower 1 h)) := by
    rw [← halfWave_operator]
    rfl
  have h₃ : radialPower 1 (radialPower 1 (inversePower 1 h)) =ᵐ[volume] radialPower 1 h :=
    (radial_inverse h).mono fun ξ hξ => by rw [radialPower,hξ,radialPower]
  obtain ⟨h₄,h₅⟩ := h₁.2 p hp
  rw [h₂]
  refine ⟨h₄.trans ?_,h₅.trans ?_⟩
  · rw [phaseOperator_congr _ (radial_inverse h)]
  · rw [phaseOperator_congr _ (radial_inverse h),phaseOperator_congr _ h₃]
    rfl

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {K η : ℝ}
    (I : FullFrequencyInput Q K η)
include I

/-- Proposition `st:active-error:assembled:theorem` with `C = KD + √2 M/(1-κ)`. -/
theorem uniform_error :
    eLpNorm (annularError Q h) 2 (flatVolume Q.slab) ≤
        ENNReal.ofReal (errorConstant K * η) * spectralNorm h ∧
      eLpNorm (annularError Q h) 2 (flatVolume Q.slab) ≤
        ENNReal.ofReal (errorConstant K * η) * spectralNorm (radialPower 1 h) ∧
      eLpNorm (fun p => covLength Q.slab p
        (diff (E := Space) (Time.Domain.closedInterval Q.pos) (annularError Q h) p)) 2
          (flatVolume Q.slab) ≤
          ENNReal.ofReal (errorConstant K * η) * spectralNorm (radialPower 1 h) := by
  have hK := I.constant
  have hη := I.eta.1.le
  have hD := ownConstant_nonneg
  have hM := I.split_nonneg
  have hs := flatVolume_ae Q.slab
  have hR : eLpNorm (annularError Q h) 2 (flatVolume Q.slab) =
      eLpNorm (fun p => size Q.slab p (field Q.phase
        (symbol Q.slab Q.phase.u (fun _ => 1) 0 0) h p)) 2 (flatVolume Q.slab) := by
    refine eLpNorm_congr_norm_ae (hs.mono fun p hp => ?_)
    rw [(error_identity hh hp.1).1,norm_mul,Complex.norm_I,one_mul,
      Real.norm_of_nonneg (size_nonneg _ _)]
    exact (symbol_scalar Q.phase hp.1 hh.integrable).symm
  have hκ : (0:ℝ) < 1-1/64 := by norm_num
  have hC : splitConstant K * η ≤ errorConstant K * η := by
    refine mul_le_mul_of_nonneg_right ?_ hη
    have h₁ : 0 ≤ splitConstant K := mul_nonneg hK (add_nonneg hD zero_le_two)
    have h₂ : (1:ℝ) ≤ √2 := Real.one_le_sqrt.mpr one_le_two
    have h₃ : splitConstant K ≤ √2 * splitConstant K / (1-1/64) := by
      rw [le_div_iff₀ hκ]
      nlinarith
    unfold errorConstant
    linarith [mul_nonneg hK hD]
  have hN : (0:ℝ) ≤ √2 * splitConstant K / (1-1/64) * η := by
    have h₁ : 0 ≤ splitConstant K := mul_nonneg hK (add_nonneg hD zero_le_two)
    positivity
  have hE : ownConstant * (K * η) ≤ errorConstant K * η := by
    have h₁ : errorConstant K * η = ownConstant * (K * η) +
        √2 * splitConstant K / (1-1/64) * η := by
      unfold errorConstant
      ring
    linarith
  refine ⟨?_,?_,?_⟩
  · rw [hR]
    have h₁ := I.power_bound hh 0 (r := 0) zero_le_one
    rw [pow_zero,mul_one] at h₁
    exact h₁.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)
  · rw [hR]
    have h₁ := I.coarea_bound hh (symbol_section Q.phase 0 0) (I.symbol_own 0 0)
    rw [pow_zero,mul_one,← ENNReal.ofReal_mul hD] at h₁
    exact h₁.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hE) _)
  · have hh' := weighted_annular hh 1
    have ha := covector_section (D := Q.slab) (boxAmplitude_param (D := Q.slab)
      (phase_param Q.phase))
    have h₁ : (fun p => covLength Q.slab p (gradientOutput Q h p)) = fun p =>
        size Q.slab p (field Q.phase (fun p θ => covTensor (covectorAmplitude (E := Space)
          (Time.Domain.closedInterval Q.pos) (boxAmplitude Q.slab Q.phase.u) (p.1,p.2,θ))) h p) :=
      funext fun p => covector_tensor Q.phase _ h p
    have h₂ : AEMeasurable (fun p => covLength Q.slab p (gradientOutput Q h p))
        (flatVolume Q.slab) := by
      rw [h₁]
      exact output_measurable Q.phase ha hh.integrable (annular_moment hh)
    have h₃ : eLpNorm (fun p => covLength Q.slab p (gradientOutput Q h p)) 2
        (flatVolume Q.slab) ≤
          ENNReal.ofReal (ownConstant * (K * η)) * spectralNorm (radialPower 1 h) := by
      rw [h₁,ENNReal.ofReal_mul hD]
      exact I.coarea_bound hh ha I.covector_own
    have hG (r : ℕ) := output_measurable Q.phase (inverseSymbol_section Q.phase r)
      hh'.integrable (annular_moment hh')
    have h₄ : ∀ᵐ p ∂flatVolume Q.slab, covLength Q.slab p (phaseOutput Q (radialPower 1 h) p) ^ 2 =
        size Q.slab p (field Q.phase (inverseSymbol Q.phase 0) (radialPower 1 h) p) ^ 2 +
          size Q.slab p (field Q.phase (inverseSymbol Q.phase 1) (radialPower 1 h) p) ^ 2 :=
      hs.mono fun p hp => covector_split Q.phase hp.1 hh'.integrable
    have h₅ := norm_pythagoras h₄ (hG 0) (I.inverse_bound hh' zero_le_one)
      (I.inverse_bound hh' le_rfl)
    have h₆ : AEMeasurable (fun p => covLength Q.slab p (phaseOutput Q (radialPower 1 h) p))
        (flatVolume Q.slab) := by
      refine (((hG 0).pow_const 2).add ((hG 1).pow_const 2)).sqrt.congr (h₄.mono fun p hp => ?_)
      change √(_ ^ 2 + _ ^ 2) = _
      rw [← hp,Real.sqrt_sq (covLength_nonneg _ _ _)]
    refine (norm_triangle_ae (hs.mono fun p hp => ?_) h₂ h₆).trans ((add_le_add h₃ h₅).trans_eq ?_)
    · rw [abs_of_nonneg (covLength_nonneg _ _ _),(error_identity hh hp.1).2,sub_eq_add_neg,
        ← neg_one_smul ℂ (phaseOutput Q (radialPower 1 h) p)]
      refine (covLength_add _ _ _ _).trans_eq ?_
      rw [covLength_smul hp.1,covLength_smul hp.1,Complex.norm_I,norm_neg,norm_one,one_mul,one_mul]
    · have h₇ : 0 ≤ splitConstant K * η / (1-1/64) := div_nonneg hM hκ.le
      rw [← mul_assoc (ENNReal.ofReal (√2)),← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← add_mul,
        ← ENNReal.ofReal_add (mul_nonneg hD (mul_nonneg hK hη))
          (mul_nonneg (Real.sqrt_nonneg _) h₇)]
      congr 2
      unfold errorConstant
      ring

end Curvature.Aggregation.AssembledError
