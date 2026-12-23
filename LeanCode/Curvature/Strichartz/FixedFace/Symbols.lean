import Curvature.Strichartz.FixedFace.LabelEnergy

/-!
# The amplitude operators of the first two derivatives

Step 1 of the proof of `st:a20-fixed-bands:estimates`, the hypotheses (E1) and (E2) of
`st:strichartz-energy-bridge:inputs`. The operator with the symbol `q_α` applied to h is a frame
derivative of the half-wave with the datum `λ⁻¹h`. The operator with the symbol `q_iq_k` is a second
derivative of the half-wave with the datum `λ⁻²h` up to the operator with the frame Hessian, and its
bound contains the inverse of a lower bound of the frequencies in the support of h.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal NNReal Real
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.FixedFace

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Harmonic (X)
open ProductSlab (Data Framed)
open Restart.Completed.Annular (phaseIntegral)
open Temporal (Leaf inclusion)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₄" => 𝓡∂ 4

universe w

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ}

section Phase

variable {a b τ : ℝ} {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] (h : Atoms.FramedSlab g J t a b o)
    {u : M × Sphere → ℝ} (U : Phase A₄ g t τ u) {f : Space → ℂ} (hf : Annular f)
include U hf

/-- The operator with the symbol `q_α` is a derivative of the half-wave with the datum `λ⁻¹f`. -/
theorem first_operator (α : Fin 4) (s : J) :
    leafNorm h 2 s (phaseIntegral u (fun x => (frameD h.setting u α x : ℂ)) f) ≤
      leafNorm h 2 s (fullD h.setting (wave u (inversePower 1 f))) := by
  refine eLpNorm_mono fun x => ?_
  have e := congrFun (partialD_wave h.setting U.smooth ((inversePower_annular hf 1).moment 1) α)
    x.val
  rw [operator,phaseIntegral_congr (radialPower_cancel 1 f)] at e
  refine le_of_eq_of_le ?_
    (PiLp.norm_apply_le (fullD h.setting (wave u (inversePower 1 f)) x.val) α)
  change _ = ‖partialD h.setting (wave u (inversePower 1 f)) α x.val‖
  rw [e,norm_mul,Complex.norm_I,one_mul]

/-- The operator with the symbol `q_iq_k` is bounded by the second derivatives of the half-wave
with the datum `λ⁻²f` and by the operator with the frame Hessian and the datum `λ⁻¹f`. -/
theorem second_operator (i k : Fin 3) (s : J) :
    leafNorm h 2 s (phaseIntegral u (fun x => (frameD h.setting u i.succ x : ℂ) *
      (frameD h.setting u k.succ x : ℂ)) f) ≤
        leafNorm h 2 s (secondD h.setting (wave u (inversePower 2 f))) +
          leafNorm h 2 s (phaseIntegral u (fun x => (frameH h.setting u i k x : ℂ))
            (inversePower 1 f)) := by
  let Q : M → ℂ := operator u (fun z => frameD h.setting u i.succ z * frameD h.setting u k.succ z) f
  let R : M → ℂ := operator u (frameH h.setting u i k) (inversePower 1 f)
  let E : M → ℂ := fun p => secondD h.setting (wave u (inversePower 2 f)) p (i,k)
  have hR : Continuous R := phaseIntegral_continuous U.continuous
    (Complex.continuous_ofReal.comp (U.hessian_continuous h.setting i k))
      (inversePower_annular hf 1).integrable
  have hQ : Continuous Q := phaseIntegral_continuous U.continuous (Complex.continuous_ofReal.comp
    ((U.frame_continuous h.setting i.succ).mul (U.frame_continuous h.setting k.succ)))
      hf.integrable
  have hE (p : M) : E p = -Q p + Complex.I * R p := secondD_inverse h.setting U.smooth hf i k p
  have hEc : Continuous E := by
    rw [show E = fun p => -Q p + Complex.I * R p from funext hE]
    exact hQ.neg.add (continuous_const.mul hR)
  have hv : Continuous (Subtype.val : Leaf J t s → M) := continuous_subtype_val
  have b₁ : leafNorm h 2 s E ≤ leafNorm h 2 s (secondD h.setting (wave u (inversePower 2 f))) :=
    eLpNorm_mono fun x => PiLp.norm_apply_le (secondD h.setting (wave u (inversePower 2 f)) x.val)
      (i,k)
  have hq : leafNorm h 2 s Q ≤ leafNorm h 2 s E + leafNorm h 2 s R := by
    refine (eLpNorm_mono_real (g := fun x : Leaf J t s => ‖E x.val‖ + ‖R x.val‖) fun x => ?_).trans
      ((eLpNorm_add_le (hEc.comp hv).norm.aestronglyMeasurable
        (hR.comp hv).norm.aestronglyMeasurable one_le_two).trans_eq
          (congrArg₂ (· + ·) (eLpNorm_norm _) (eLpNorm_norm _)))
    have he : Q x.val = Complex.I * R x.val - E x.val := by rw [hE]; ring
    rw [he]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul,Complex.norm_I,one_mul,add_comm]
  refine le_of_eq_of_le (congrArg (fun a => leafNorm h 2 s (phaseIntegral u a f)) ?_)
    (hq.trans (add_le_add_left b₁ _))
  exact funext fun x => (Complex.ofReal_mul _ _).symm

end Phase

namespace NormalLabels

variable {S : ℝ} {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    {h : Atoms.FramedSlab g J t 0 S o} {D : Data S} {Ψ : M ≃ₜ D.full.J × Space}
    (L : NormalLabels h D.toFramed Ψ) {Λ K ε m η : ℝ} (hW : WaveData D Λ K ε m η) {σ : Sign}
    (hC : InitialClass D σ) {CI N : ℝ≥0} (h₁ : Inputs.I1 h (slabPhase D Ψ σ) CI)
    (e₁ : Inputs.Er1 h (slabPhase D Ψ σ) N)
include L hW hC h₁ e₁

/-- (E1) with the constant `E₁`. -/
theorem first_symbol : Inputs.E1 h (slabPhase D Ψ σ) (firstRate (waveConstant K) CI N) :=
  fun f hf α s => (first_operator h (L.phase hW σ) hf α s).trans
    ((L.first_energy hW hC h₁ e₁ (inversePower_annular hf 1) s).trans_eq
      (congrArg (_ * ·) (eLpNorm_congr_ae (radialPower_cancel 1 f))))

variable (h₂ : Inputs.I2 h (slabPhase D Ψ σ) CI) (e₂ : Inputs.Er2 h (slabPhase D Ψ σ) N)
  (U : Phase A₄ g t σ.val (slabPhase D Ψ σ)) (hA : Inputs.Amp U 2) {CH : ℝ≥0}
  (hH : Inputs.hessianTrace h U ≤ CH)
include h₂ e₂ hA hH

/-- The operator with the symbol `q_iq_k` on data with frequencies at least μ is bounded by
`B + D μ⁻¹`. -/
theorem second_symbol {f : Space → ℂ} (hf : Annular f) {μ : ℝ} (hμ : 0 < μ)
    (hs : ∀ᵐ ξ, ‖ξ‖ < μ → f ξ = 0) (i k : Fin 3) (s : J) :
    leafNorm h 2 s (phaseIntegral (slabPhase D Ψ σ) (fun x =>
      (frameD h.setting (slabPhase D Ψ σ) i.succ x : ℂ) *
        (frameD h.setting (slabPhase D Ψ σ) k.succ x : ℂ)) f) ≤
      (secondRate (waveConstant K) CI N CH +
        graphRate (waveConstant K) η.toNNReal CI * ENNReal.ofReal μ⁻¹) * spectralNorm f := by
  have b₁ := L.second_energy hW hC h₁ e₁ h₂ e₂ (inversePower_annular hf 2) s
  have b₂ := (le_iSup _ s).trans (U.hessian_slice h (Cb := 2) (fun p θ => (hA.2 p θ).2) hH hf i k)
  have hi : (fun ξ => (‖ξ‖:ℂ)⁻¹ * f ξ) = inversePower 1 f :=
    funext fun ξ => by rw [inversePower,pow_one]
  rw [hi] at b₂
  have b₃ : spectralNorm (radialPower 1 (inversePower 2 f)) ≤ ENNReal.ofReal μ⁻¹ * spectralNorm f :=
    (eLpNorm_congr_ae (radialPower_inversePower 1 1 f)).le.trans (inversePower_norm hμ hs)
  have b₄ : spectralNorm (radialPower 2 (inversePower 2 f)) = spectralNorm f :=
    eLpNorm_congr_ae (radialPower_cancel 2 f)
  rw [b₄] at b₁
  refine (second_operator h U hf i k s).trans ((add_le_add (b₁.trans (add_le_add_right
    (mul_le_mul_right b₃ _) _)) b₂).trans_eq ?_)
  rw [secondRate,ENNReal.coe_add]
  change _ + _ + (hessianRate CH : ℝ≥0∞) * spectralNorm f = _
  ring

/-- (E2) at the frequencies `2^j ≥ 1` with the constant `B + 4D`. -/
theorem symbol_high (j : ℕ) : Inputs.E2At h (slabPhase D Ψ σ) j
    (secondRate (waveConstant K) CI N CH + 4 * graphRate (waveConstant K) η.toNNReal CI) := by
  intro i k f hf hs s
  have hμ : (0:ℝ) < 2 ^ ((j:ℤ) - 2) := zpow_pos two_pos _
  refine (L.second_symbol hW hC h₁ e₁ h₂ e₂ U hA hH hf hμ
    (hs.mono fun ξ hξ hl => hξ fun hm => hl.not_ge hm.1) i k s).trans (mul_le_mul_left ?_ _)
  rw [ENNReal.coe_add,ENNReal.coe_mul,mul_comm ((4:ℝ≥0):ℝ≥0∞)]
  refine add_le_add_right (mul_le_mul_right ?_ _) _
  have h₄ : ((2:ℝ) ^ ((j:ℤ) - 2))⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ hμ (by norm_num),show (4:ℝ)⁻¹ = 2 ^ (-2:ℤ) by norm_num]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  refine (ENNReal.ofReal_le_ofReal h₄).trans_eq ?_
  rw [ENNReal.ofReal_ofNat]
  rfl

/-- The hypothesis of the low annuli at the frequency `μ < 1` with the constant `B + 2D`. -/
theorem symbol_low {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1) : Inputs.E2Low h (slabPhase D Ψ σ) μ
    (secondRate (waveConstant K) CI N CH + 2 * graphRate (waveConstant K) η.toNNReal CI) := by
  intro i k f hf hs s
  have hann : Annular f := .congr ((radialPower_annular hμ hf hs 0).1)
    (.of_forall fun ξ => by rw [radialPower,pow_zero,one_mul])
  refine (L.second_symbol hW hC h₁ e₁ h₂ e₂ U hA hH hann (half_pos hμ)
    (hs.mono fun ξ hξ hl => hξ fun hm => hl.not_ge hm.1) i k s).trans (mul_le_mul_left ?_ _)
  set B := secondRate (waveConstant K) CI N CH
  set G := graphRate (waveConstant K) η.toNNReal CI
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_coe_nnreal (p := G),
    ← ENNReal.ofReal_mul G.coe_nonneg,← ENNReal.ofReal_add B.coe_nonneg (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ : (B:ℝ) ≤ B * μ⁻¹ := le_mul_of_one_le_right B.coe_nonneg ((one_le_inv₀ hμ).mpr hμ₁)
  have he : (μ/2)⁻¹ = 2 * μ⁻¹ := by rw [inv_div,div_eq_mul_inv]
  rw [he,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
  linarith

end NormalLabels
end Curvature.Strichartz.FixedFace
