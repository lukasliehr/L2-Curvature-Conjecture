import Curvature.Strichartz.FixedFace.Annular
import Curvature.Strichartz.FixedFace.LabelMeasures
import Curvature.Strichartz.Parametrix.Annular.Result

/-!
# The two spectral weights on the fixed faces

Step 1 of the proof of `st:a20-fixed-bands:estimates`. The exact energy estimates of the product
hold on the slab in normal labels. Applied to the data `λ⁻¹h` and `λ⁻²h` they bound the amplitude
operators with the symbols `q_α` and `q_iq_k`, the second with a remainder from the frame Hessian
of the phase and with a term which depends on the lower bound of the frequencies.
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
open Restart.Completed (HomOne)
open Temporal (Leaf inclusion)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₄" => 𝓡∂ 4

section Spectral

variable {f : Space → ℂ}

theorem radialPower_class (hf : Annular f) (m : ℕ) : Annular (radialPower m f) := by
  obtain ⟨r₁,r₂,h₁,h₂,hA⟩ := hf.support
  refine ⟨hf.memLp.of_le_mul (c := r₂ ^ m) (radialPower_aestronglyMeasurable hf.memLp.1 m) ?_,
    r₁,r₂,h₁,h₂,?_⟩
  · filter_upwards [hA] with ξ hξ
    rw [radialPower_norm]
    by_cases hm : ξ ∈ {ξ : Space | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm.2 m) (norm_nonneg _)
    · rw [hξ hm,norm_zero,mul_zero,mul_zero]
  · filter_upwards [hA] with ξ hξ hn
    rw [radialPower,hξ hn,mul_zero]

/-- `λ^m (λ^{-m} f) = f` almost everywhere. -/
theorem radialPower_cancel (m : ℕ) (f : Space → ℂ) :
    radialPower m (inversePower m f) =ᵐ[volume] f := by
  have h := radialPower_inversePower m 0 f
  rw [add_zero] at h
  exact h.trans (.of_forall fun ξ => by rw [inversePower,pow_zero,inv_one,one_mul])

/-- Division by the frequency costs the inverse of a lower bound of the frequencies. -/
theorem inversePower_norm {μ : ℝ} (hμ : 0 < μ) (hs : ∀ᵐ ξ, ‖ξ‖ < μ → f ξ = 0) :
    spectralNorm (inversePower 1 f) ≤ ENNReal.ofReal μ⁻¹ * spectralNorm f := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hs.mono fun ξ hξ => ?_) 2
  rw [inversePower,pow_one,norm_mul,norm_inv,Complex.norm_real,norm_norm]
  rcases lt_or_ge ‖ξ‖ μ with hm | hm
  · rw [hξ hm,norm_zero,mul_zero,mul_zero]
  · exact mul_le_mul_of_nonneg_right (inv_anti₀ hμ hm) (norm_nonneg _)

end Spectral

/-- The constant `C_W = 10⁶K_W²`. -/
def waveConstant (K : ℝ) : ℝ≥0 := Real.toNNReal (10 ^ 6 * K ^ 2)

/-- The constant `E₁ = √2 C_W (C_in + Kη)`, where N stands for the product `Kη`. -/
def firstRate (CW CI N : ℝ≥0) : ℝ≥0 := Real.toNNReal √2 * CW * (CI + N)

/-- The constant `2√2π C_b^{1/2} C_H` at `C_b = 2`. -/
def hessianRate (CH : ℝ≥0) : ℝ≥0 := Real.toNNReal (2 * √2 * π * ((2:ℝ≥0):ℝ) ^ (1/2:ℝ) * CH)

/-- The constant `B = C_W (C_in + Kη) + 2√2π C_b^{1/2} C_H`. -/
def secondRate (CW CI N CH : ℝ≥0) : ℝ≥0 := CW * (CI + N) + hessianRate CH

/-- The constant `D = C_W η_* C_in`. -/
def graphRate (CW η CI : ℝ≥0) : ℝ≥0 := CW * η * CI

/-- The values `(S_σf,TS_σf)|₀` belong to `Ḣ¹(dx) × L²(dx)` for all annular data, with the
position in `L⁶(dx)` and its weak differential in `L²(dx)`. -/
def InitialClass {S : ℝ} (D : Data S) (σ : Sign) : Prop := ∀ f, Annular f →
  (∃ v : HomOne, (v.value : Space → ℂ) =ᵐ[volume]
    fun x => wave (jointPhase D σ) f (initial D.toFramed,x)) ∧
    MemLp (fun x => partialD (D.setting D.full) (wave (jointPhase D σ) f) 0
      (initial D.toFramed,x)) 2 volume

universe w

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {S : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]

namespace NormalLabels

variable {h : Atoms.FramedSlab g J t 0 S o} {D : Data S} {Ψ : M ≃ₜ D.full.J × Space}
  (L : NormalLabels h D.toFramed Ψ) {Λ K ε m η : ℝ} (hW : WaveData D Λ K ε m η) {σ : Sign}
include L hW

section Data

variable {f : Space → ℂ} (hf : Annular f)
include hf

theorem first_data : Inputs.firstData h (wave (slabPhase D Ψ σ) f) =
    energyOne D.toFramed D.full (wave (jointPhase D σ) f) (initial D.toFramed) := by
  have hp := smoothParts_iff.mpr (hW.wave_extends σ hf)
  have hm : MDifferentiable A 𝓘(ℝ,ℂ) (wave (jointPhase D σ) f) := fun q => hp.mdifferentiable q
  rw [wave_map,Inputs.firstData,L.spatial_map hm,L.partial_map hm,L.leaf_norm,L.leaf_norm]
  rfl

theorem second_data : Inputs.secondData h (wave (slabPhase D Ψ σ) f) =
    energyTwo D.toFramed D.full (wave (jointPhase D σ) f) (initial D.toFramed) := by
  have hp := smoothParts_iff.mpr (hW.wave_extends σ hf)
  rw [wave_map,Inputs.secondData,L.hessian_map hp,L.spatial_time_map hp,L.leaf_norm,L.leaf_norm]
  rfl

theorem source_norm : spaceNorm h 2 (boxD h.setting (wave (slabPhase D Ψ σ) f)) =
    D.total D.full 2 (boxD (D.setting D.full) (wave (jointPhase D σ) f)) := by
  rw [wave_map,L.box_map (smoothParts_iff.mpr (hW.wave_extends σ hf)),L.space_norm]

theorem source_differential :
    spaceNorm h 2 (spatialD h.setting (boxD h.setting (wave (slabPhase D Ψ σ) f))) =
      D.total D.full 2 (spatialD (D.setting D.full)
        (boxD (D.setting D.full) (wave (jointPhase D σ) f))) := by
  rw [wave_map,L.spatial_box_map (smoothParts_iff.mpr (hW.wave_extends σ hf)),L.space_norm]

end Data

variable (hC : InitialClass D σ) {CI N : ℝ≥0} (h₁ : Inputs.I1 h (slabPhase D Ψ σ) CI)
  (e₁ : Inputs.Er1 h (slabPhase D Ψ σ) N)
include hC h₁ e₁

/-- The first energy of a half-wave on every leaf, with the constant `√2 C_W (C_in + Kη)`. -/
theorem first_energy {f : Space → ℂ} (hf : Annular f) (s : J) :
    leafNorm h 2 s (fullD h.setting (wave (slabPhase D Ψ σ) f)) ≤
      firstRate (waveConstant K) CI N * spectralNorm (radialPower 1 f) := by
  have hp := smoothParts_iff.mpr (hW.wave_extends σ hf)
  have hm : MDifferentiable A 𝓘(ℝ,ℂ) (wave (jointPhase D σ) f) := fun q => hp.mdifferentiable q
  have hb := e₁ f hf
  rw [L.source_norm hW hf] at hb
  have hF : MemLp (boxD (D.setting D.full) (wave (jointPhase D σ) f)) 2 (D.vol D.full) :=
    ⟨(extends_continuous (smoothParts_iff.mp (hp.box (D.setting D.full)))).aestronglyMeasurable,
      hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (radialPower_class hf 1).memLp.2)⟩
  obtain ⟨hv,hw⟩ := hC f hf
  obtain ⟨h₆,hx⟩ := (homOne_iff (slice_contDiff (hW.wave_extends σ hf) _)).mp hv
  have hE := (hW.annular_energy σ hf hF h₆ hx hw).1.2.2 (labelTime h D.toFramed s)
  rw [← L.leaf_norm,← L.full_map hm,← wave_map,← L.first_data hW hf] at hE
  refine hE.trans ?_
  have hc : ENNReal.ofReal (√2 * (100 * (10 ^ 4 * K ^ 2))) =
      ((Real.toNNReal √2 * waveConstant K : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),ENNReal.coe_mul]
    exact congrArg (ENNReal.ofReal √2 * ENNReal.ofReal ·) (by ring)
  rw [hc,firstRate,ENNReal.coe_mul _ (CI + N),mul_assoc,ENNReal.coe_add,add_mul]
  exact mul_le_mul_right (add_le_add (h₁ f hf) hb) _

variable (h₂ : Inputs.I2 h (slabPhase D Ψ σ) CI) (e₂ : Inputs.Er2 h (slabPhase D Ψ σ) N)
include h₂ e₂

/-- The second energy of a half-wave on every leaf. The first data enter with the weight `η_*`. -/
theorem second_energy {f : Space → ℂ} (hf : Annular f) (s : J) :
    leafNorm h 2 s (secondD h.setting (wave (slabPhase D Ψ σ) f)) ≤
      (waveConstant K * (CI + N) : ℝ≥0) * spectralNorm (radialPower 2 f) +
        graphRate (waveConstant K) η.toNNReal CI * spectralNorm (radialPower 1 f) := by
  have hp := smoothParts_iff.mpr (hW.wave_extends σ hf)
  have hb := e₁ f hf
  rw [L.source_norm hW hf] at hb
  have hF : MemLp (boxD (D.setting D.full) (wave (jointPhase D σ) f)) 2 (D.vol D.full) :=
    ⟨(extends_continuous (smoothParts_iff.mp (hp.box (D.setting D.full)))).aestronglyMeasurable,
      hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (radialPower_class hf 1).memLp.2)⟩
  obtain ⟨hv,hw⟩ := hC f hf
  obtain ⟨h₆,hx⟩ := (homOne_iff (slice_contDiff (hW.wave_extends σ hf) _)).mp hv
  have hN := (radialPower_class hf 2).memLp.2
  have hd := h₂ f hf
  have hg := e₂ f hf
  have hz := (h₁ f hf)
  rw [L.second_data hW hf] at hd
  rw [L.source_differential hW hf] at hg
  rw [L.first_data hW hf] at hz
  have hd' := hd.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hN)
  have hE := ((le_iSup _ (labelTime h D.toFramed s)).trans ((hW.annular_energy σ hf hF h₆ hx hw).2
    (le_self_add.trans_lt hd') (le_add_self.trans_lt hd')
      (hg.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hN))).2.1)
  rw [← L.leaf_norm,← L.second_map hp,← wave_map] at hE
  refine hE.trans ?_
  have hc : ENNReal.ofReal (100 * (10 ^ 4 * K ^ 2)) = (waveConstant K : ℝ≥0∞) :=
    congrArg ENNReal.ofReal (by ring)
  rw [hc,graphRate,mul_add,ENNReal.coe_mul,ENNReal.coe_mul,ENNReal.coe_mul,mul_assoc,mul_assoc,
    mul_assoc,ENNReal.coe_add,add_mul]
  exact add_le_add (mul_le_mul_right (add_le_add hd hg) _)
    (mul_le_mul_right (mul_le_mul_right (le_self_add.trans hz) _) _)

end NormalLabels
end Curvature.Strichartz.FixedFace
