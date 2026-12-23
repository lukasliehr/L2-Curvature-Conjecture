import Curvature.Aggregation.AssembledError.Covector
import Curvature.Aggregation.AssembledError.PowerBounds
import Curvature.Optical.Lapse.FixedExterior.Values

/-!
# The inverse lapse and the covector output `A_{c du}`

Step 3 of the proof of `st:active-error:assembled:theorem`. The additional assertion of the coarea
argument with `l = -1` and `m = 0` bounds `A_{cb⁻¹N^{⊗r}}H` by `Mη(1-κ)⁻¹‖H‖` for `r = 0,1`. Since
`du(T) = b⁻¹` and `du(e_i) = -b⁻¹g(N,e_i)` in a slice frame independent of the angle, the observer
length of `A_{c du}H` is the Euclidean length of the two outputs.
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
open Optical.PhaseSlab (OpticalSlab adapted_frame diff_T exists_slice_frame flatVolume size size_sq
  smooth_phase)
open Spectral (field integrand integrand_apply integrand_origin synthesis synthesis_map value)
open Strichartz (Annular spectralNorm)

theorem synthesis_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (φ : Sphere → ℝ)
    (a : Sphere → V) (h : Space → ℂ) :
    synthesis φ (fun θ => -a θ) h = -synthesis φ a h := by
  rw [synthesis,synthesis,← integral_neg]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp only [hξ,integrand_origin,neg_zero]
  · simp only [integrand_apply _ _ h hξ,smul_neg]

section Point

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ,Space) ∞ M] {D : NormalSlab J Space M}
    (P : PositivePhase D ChartPlane (univ : Set Sphere)) {p : ℝ × M} {h : Space → ℂ}

/-- The symbol `cb⁻¹N^{⊗r}` with the normal lowered. -/
def inverseSymbol (r : ℕ) (p : ℝ × M) (θ : Sphere) : (ℝ × Space) [×r]→L[ℝ] ℂ :=
  (((P.b p θ)⁻¹ : ℝ) : ℂ) • symbol D P.u (fun _ => 1) 0 r p θ

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
theorem inverseSymbol_apply (r : ℕ) (p : ℝ × M) (θ : Sphere) (v : Fin r → ℝ × Space) :
    inverseSymbol P r p θ v = (((P.b p θ)⁻¹ * boxAmplitude D P.u (p.1,p.2,θ) *
      ∏ i, D.metric p (P.N p θ) (v i) : ℝ) : ℂ) := by
  rw [inverseSymbol,symbol_eq,pow_zero,mul_one,smul_smul,← Complex.ofReal_mul,
    smul_apply,power_apply,smul_eq_mul,← Complex.ofReal_mul]

variable (hp : p.1 ∈ J.carrier)
include hp

theorem lapse_angle_continuous : Continuous fun θ => P.b p θ :=
  (Optical.PhaseSlab.joint_continuousOn (P := P) Optical.PhaseSlab.joint_b).comp_continuous
    (f := fun θ : Sphere => ((p,θ) : (ℝ × M) × Sphere)) (Continuous.prodMk_right p)
    fun _ => ⟨⟨hp,mem_univ _⟩,mem_univ _⟩

theorem inverseSymbol_continuous (r : ℕ) : Continuous fun θ => inverseSymbol P r p θ :=
  smul_continuous (Complex.continuous_ofReal.comp ((lapse_angle_continuous P hp).inv₀
    fun θ => (P.b_pos hp (mem_univ θ)).ne')) (symbol_continuous P hp 0 r)

omit hp in
/-- The symbol `cb⁻¹N^{⊗r}` is an admissible amplitude. -/
theorem inverseSymbol_section [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (r : ℕ) : TensorCoarea.TensorSection D univ (inverseSymbol P r) := by
  have h₁ := observer_power_borel P (-1) 0
  simp only [pow_zero,mul_one,zpow_neg_one] at h₁
  refine tensor_mul (symbol_section P 0 r) (c := fun p θ => (P.b p θ)⁻¹) h₁ fun p => ?_
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((lapse_angle_continuous P p.2.1).inv₀ fun θ => (P.b_pos p.2.1 (mem_univ θ)).ne').continuousOn
  exact ⟨C,fun θ => hC θ (mem_univ θ)⟩

variable (hh : Integrable h volume)
include hh

theorem inverseSymbol_field (r : ℕ) (v : Fin r → ℝ × Space) :
    field P (inverseSymbol P r) h p v = synthesis (fun θ => P.u (p.1,p.2,θ))
      (fun θ => (((P.b p θ)⁻¹ * boxAmplitude D P.u (p.1,p.2,θ) *
        ∏ i, D.metric p (P.N p θ) (v i) : ℝ) : ℂ)) h := by
  have h₁ : Integrable (integrand (fun θ => P.u (p.1,p.2,θ)) (inverseSymbol P r p) h) volume :=
    synthesis_integrable (param_continuous (phase_param P) hp) (inverseSymbol_continuous P hp r) hh
  have h₂ := synthesis_map (value v) h₁
  refine Eq.trans h₂ (congrArg (fun a => synthesis (fun θ => P.u (p.1,p.2,θ)) a h)
    (funext fun θ => ?_))
  exact inverseSymbol_apply P r p θ v

/-- The components of the covector `A_{c du}h`. -/
theorem covector_output (X : ℝ × Space) :
    phaseOperator P.u (fun q => (boxAmplitude D P.u q : ℂ) • covectorAmplitude J P.u q) h p X =
      synthesis (fun θ => P.u (p.1,p.2,θ)) (fun θ => ((boxAmplitude D P.u (p.1,p.2,θ) *
        diff J (P.phase θ) p X : ℝ) : ℂ)) h := by
  let a : Sphere → ℝ × Space →L[ℝ] ℂ := fun θ =>
    (boxAmplitude D P.u (p.1,p.2,θ) : ℂ) • covectorAmplitude J P.u (p.1,p.2,θ)
  have ha : Continuous a := smul_continuous (Complex.continuous_ofReal.comp
    (param_continuous (boxAmplitude_param (D := D) (phase_param P)) hp))
    (covectorAmplitude_continuous (phase_param P) hp)
  have h₁ : Integrable (integrand (fun θ => P.u (p.1,p.2,θ)) (fun θ => covTensor (a θ)) h)
      volume := synthesis_integrable (param_continuous (phase_param P) hp)
    (covTensor_continuous.comp ha) hh
  have h₂ := covTensor_synthesis (fun θ => P.u (p.1,p.2,θ)) a h
  have h₃ := synthesis_map (value fun _ : Fin 1 => X) h₁
  rw [← h₂] at h₃
  refine Eq.trans h₃ (congrArg (fun a => synthesis (fun θ => P.u (p.1,p.2,θ)) a h)
    (funext fun θ => ?_))
  rw [Complex.ofReal_mul]
  rfl

/-- The observer length of `A_{c du}h` is the Euclidean length of `A_{cb⁻¹}h` and `A_{cb⁻¹N}h`. -/
theorem covector_split :
    covLength D p (phaseOperator P.u
      (fun q => (boxAmplitude D P.u q : ℂ) • covectorAmplitude J P.u q) h p) ^ 2 =
        size D p (field P (inverseSymbol P 0) h p) ^ 2 +
          size D p (field P (inverseSymbol P 1) h p) ^ 2 := by
  obtain ⟨c,hc⟩ := exists_slice_frame D hp
  obtain ⟨b,h₀,hs,hb⟩ := adapted_frame D hp hc
  have h₁ : size D p (field P (inverseSymbol P 1) h p) ^ 2 =
      ∑ i, ‖field P (inverseSymbol P 1) h p fun _ => b i‖ ^ 2 := by
    rw [size_sq D hp hb]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun I => ?_
    refine congrArg (fun v => ‖field P (inverseSymbol P 1) h p v‖ ^ 2) (funext fun i => ?_)
    rw [Subsingleton.elim i default]
    rfl
  have hT (θ : Sphere) : diff J (P.phase θ) p (D.T p) = (P.b p θ)⁻¹ := by
    rw [diff_T (smooth_phase P (mem_univ θ)) hp]
    exact (inv_inv _).symm
  have h₂ : field P (inverseSymbol P 1) h p (fun _ => D.T p) = 0 := by
    rw [inverseSymbol_field P hp hh]
    have h₃ (θ : Sphere) : (((P.b p θ)⁻¹ * boxAmplitude D P.u (p.1,p.2,θ) *
        ∏ _i : Fin 1, D.metric p (P.N p θ) (D.T p) : ℝ) : ℂ) = 0 := by
      have h₄ : D.metric p (P.N p θ) (D.T p) = 0 := by
        rw [normal_lowered P hp]
        change -(P.b p θ * diff J (P.phase θ) p (0,0)) = 0
        rw [show ((0:ℝ),(0:Space)) = 0 from rfl,map_zero,mul_zero,neg_zero]
      rw [Fin.prod_univ_one,h₄,mul_zero,Complex.ofReal_zero]
    simp only [h₃]
    refine (integral_congr_ae (.of_forall fun ξ => ?_)).trans (integral_zero _ _)
    by_cases hξ : ξ = 0
    · rw [hξ,integrand_origin]
    · rw [integrand_apply _ _ h hξ,smul_zero]
  have h₃ (i : Fin 3) : ‖field P (inverseSymbol P 1) h p fun _ => ((0:ℝ),c i)‖ =
      ‖phaseOperator P.u (fun q => (boxAmplitude D P.u q : ℂ) • covectorAmplitude J P.u q) h p
        (0,c i)‖ := by
    rw [inverseSymbol_field P hp hh,covector_output P hp hh,← norm_neg (synthesis _ _ h),
      ← synthesis_neg]
    refine congrArg (fun a => ‖synthesis (fun θ => P.u (p.1,p.2,θ)) a h‖) (funext fun θ => ?_)
    rw [Fin.prod_univ_one,normal_lowered P hp,← Complex.ofReal_neg]
    congr 1
    field_simp [(P.b_pos hp (mem_univ θ)).ne']
  rw [Fin.sum_univ_succ,h₀,h₂,norm_zero,zero_pow two_ne_zero,zero_add] at h₁
  simp only [hs,h₃] at h₁
  rw [covLength_frame hp hc,h₁,size_scalar hp,inverseSymbol_field P hp hh,
    covector_output P hp hh]
  congr 3
  refine congrArg (fun a => synthesis (fun θ => P.u (p.1,p.2,θ)) a h) (funext fun θ => ?_)
  rw [hT,Finset.univ_eq_empty,Finset.prod_empty,mul_one,mul_comm]

end Point

namespace FullFrequencyInput

variable {S : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ,Space) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {Q : OpticalSlab S M} {K η : ℝ} (I : FullFrequencyInput Q K η) {h : Space → ℂ}
include I

theorem split_nonneg : 0 ≤ splitConstant K * η :=
  mul_nonneg (mul_nonneg I.constant (add_nonneg ownConstant_nonneg zero_le_two)) I.eta.1.le

variable (hh : Annular h)
include hh

omit I in
theorem finite_factor {c : ℝ} (hc : 0 ≤ c) : ENNReal.ofReal c * spectralNorm h =
    ENNReal.ofReal (c * (spectralNorm h).toReal) := by
  have h₁ : spectralNorm h ≠ ⊤ := hh.memLp.2.ne
  rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_toReal h₁]

/-- The bounds of step 2 for the family of powers which enters the coarea lemma. -/
theorem power_family (m : ℕ) {r : ℕ} (hr : r ≤ 1) :
    eLpNorm (fun p => size Q.slab p (field Q.phase (fun q θ =>
      (((Q.phase.b q θ - 1) ^ m : ℝ) : ℂ) • symbol Q.slab Q.phase.u (fun _ => 1) 0 r q θ) h p)) 2
        (flatVolume Q.slab) ≤
          ENNReal.ofReal (splitConstant K * η * (spectralNorm h).toReal * (1/64) ^ m) := by
  have h₁ : (fun (q : ℝ × M) (θ : Sphere) => (((Q.phase.b q θ - 1) ^ m : ℝ) : ℂ) •
      symbol Q.slab Q.phase.u (fun _ => 1) 0 r q θ) = symbol Q.slab Q.phase.u (fun _ => 1) m r :=
    funext fun q => funext fun θ => symbol_power Q.phase m r q θ
  rw [h₁]
  refine (I.power_bound hh m hr).trans_eq ?_
  rw [finite_factor hh (mul_nonneg I.split_nonneg (by positivity))]
  congr 1
  ring

/-- Step 3 of the proof. The inverse lapse costs `(1-κ)⁻¹`. -/
theorem inverse_bound {r : ℕ} (hr : r ≤ 1) :
    eLpNorm (fun p => size Q.slab p (field Q.phase (inverseSymbol Q.phase r) h p)) 2
      (flatVolume Q.slab) ≤
        ENNReal.ofReal (splitConstant K * η / (1-1/64)) * spectralNorm h := by
  have hκ : (1/64 : ℝ) ∈ Ioo (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hβ : ∀ t ∈ Icc 0 S, ∀ x θ, |Q.phase.b (t,x) θ - 1| ≤ 1/64 :=
    fun t ht x θ => (I.beta t ht x θ).trans (by norm_num)
  have hf : tensorOwn Q.phase (symbol Q.slab Q.phase.u (fun _ => 1) 0 r) ≠ ⊤ :=
    ((I.symbol_own 0 r).trans_lt ENNReal.ofReal_lt_top).ne
  have hH : 0 ≤ splitConstant K * η * (spectralNorm h).toReal :=
    mul_nonneg I.split_nonneg ENNReal.toReal_nonneg
  have h₂ := (observer_lapse_coarea Q.phase (symbol_section Q.phase 0 r) (B := 1+1/64/2)
    (fun t ht x θ => I.b_le ht x θ) hh.integrable (annular_moment hh)).2.2.2
  have h₃ := h₂ (1/64) (splitConstant K * η * (spectralNorm h).toReal) hκ hβ hf hH
    (fun m => I.power_family hh m hr) 0 (-1) (by simp)
  have h₄ : (fun (q : ℝ × M) (θ : Sphere) =>
      ((Q.phase.b q θ ^ (-1:ℤ) * (Q.phase.b q θ - 1) ^ 0 : ℝ) : ℂ) •
        symbol Q.slab Q.phase.u (fun _ => 1) 0 r q θ) = inverseSymbol Q.phase r :=
    funext fun q => funext fun θ => by rw [pow_zero,mul_one,zpow_neg_one,inverseSymbol]
  rw [h₄] at h₃
  refine h₃.trans_eq ?_
  rw [finite_factor hh (div_nonneg I.split_nonneg (by norm_num))]
  congr 1
  ring

end FullFrequencyInput

end Curvature.Aggregation.AssembledError
