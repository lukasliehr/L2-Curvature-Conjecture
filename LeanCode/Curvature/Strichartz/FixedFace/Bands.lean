import Curvature.Strichartz.FixedFace.Symbols
import Curvature.Strichartz.Parametrix.Dispersion
import Curvature.Strichartz.Parametrix.Windows

/-!
# Band estimates for the half-waves on the fixed faces

Theorem `st:a20-fixed-bands:estimates`. The wave data on the product `[0,S] × ℝ³` and a framed
maximal slab have the same normal labels. If the phase satisfies the conditions of the dispersion
lemma, its frame Hessian the trace and fourth power bounds on its own level sets, and the half-waves
the bounds for the initial values and for the sources, then the first and second spatial derivatives
of every dyadic band of a half-wave are bounded in `L⁴`, for negative bands also in `L²L⁷`. The
constant is an explicit function of the listed bounds. It does not depend on the sign, the band, the
set of times, the length of the interval or the coordinate bounds of the metric.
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
open Temporal (Leaf inclusion)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₄" => 𝓡∂ 4

/-- A nonnegative smooth function supported on `[1/2,2]` with `∑_{p ∈ ℤ} ψ(2^{-p}λ) = 1` for
`λ > 0`. -/
structure BandPartition (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  nonneg : ∀ r, 0 ≤ ψ r
  support : tsupport ψ ⊆ Icc (1/2) 2
  sum : ∀ r, 0 < r → HasSum (fun p : ℤ => ψ ((2:ℝ) ^ (-p) * r)) 1

/-- The band `f_p(ξ) = ψ(2^{-p}|ξ|) f(ξ)`. -/
def bandPiece (ψ : ℝ → ℝ) (f : Space → ℂ) (p : ℤ) (ξ : Space) : ℂ :=
  (ψ ((2:ℝ) ^ (-p) * ‖ξ‖) : ℂ) * f ξ

/-- The band cutoff of a profile is such a function. -/
theorem _root_.Curvature.Strichartz.Profile.band_partition (P : Profile) : BandPartition P.band :=
  ⟨P.band_smooth,fun r => (P.band_range r).1,P.band_support,fun _ hr => P.partition_homogeneous hr⟩

namespace BandPartition

variable {ψ : ℝ → ℝ} (h : BandPartition ψ)
include h

theorem zero_of_notMem {r : ℝ} (hr : r ∉ Icc (1/2) 2) : ψ r = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => hr (h.support hm)

theorem le_one (r : ℝ) : ψ r ≤ 1 := by
  rcases le_or_gt r 0 with hr | hr
  · rw [h.zero_of_notMem fun hm => by linarith [hm.1]]
    exact zero_le_one
  · have hs := le_hasSum (h.sum r hr) 0 fun p _ => h.nonneg _
    rwa [neg_zero,zpow_zero,one_mul] at hs

variable {f : Space → ℂ} (p : ℤ)

/-- The band p vanishes off `2^p/2 ≤ λ ≤ 2·2^p`. -/
theorem piece_support {ξ : Space} (hξ : ‖ξ‖ ∉ Icc ((2:ℝ) ^ p / 2) (2 * 2 ^ p)) :
    bandPiece ψ f p ξ = 0 := by
  have hp : (0:ℝ) < 2 ^ p := zpow_pos two_pos p
  rw [bandPiece,h.zero_of_notMem fun hm => hξ ?_,Complex.ofReal_zero,zero_mul]
  rw [zpow_neg,inv_mul_eq_div,mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp] at hm
  exact ⟨by linarith [hm.1],hm.2⟩

variable (hf : MemLp (radialPower 2 f) 2 volume)
include hf

/-- The weighted band is square integrable. -/
theorem piece_weight : MemLp (radialPower 2 (bandPiece ψ f p)) 2 volume := by
  have hm : Continuous fun ξ : Space => (ψ ((2:ℝ) ^ (-p) * ‖ξ‖) : ℂ) :=
    Complex.continuous_ofReal.comp (h.smooth.continuous.comp (continuous_const.mul continuous_norm))
  have he : radialPower 2 (bandPiece ψ f p) =
      fun ξ => (ψ ((2:ℝ) ^ (-p) * ‖ξ‖) : ℂ) * radialPower 2 f ξ := by
    funext ξ
    rw [radialPower,bandPiece,radialPower]
    ring
  rw [he]
  refine hf.of_le_mul (c := 1) (hm.aestronglyMeasurable.mul hf.1) (.of_forall fun ξ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (h.nonneg _)]
  exact mul_le_mul_of_nonneg_right (h.le_one _) (norm_nonneg _)

/-- The band is square integrable with `‖f_p‖₂ ≤ 4 μ⁻² ‖λ² f_p‖₂` at `μ = 2^p`. -/
theorem piece_norm : MemLp (bandPiece ψ f p) 2 volume ∧ spectralNorm (bandPiece ψ f p) ≤
    ENNReal.ofReal (4 * (((2:ℝ) ^ p) ^ 2)⁻¹) * spectralNorm (radialPower 2 (bandPiece ψ f p)) := by
  have hp : (0:ℝ) < 2 ^ p := zpow_pos two_pos p
  have hw := h.piece_weight p hf
  have hb (ξ : Space) : ‖bandPiece ψ f p ξ‖ ≤
      4 * (((2:ℝ) ^ p) ^ 2)⁻¹ * ‖radialPower 2 (bandPiece ψ f p) ξ‖ := by
    rw [radialPower_norm]
    by_cases hm : ‖ξ‖ ∈ Icc ((2:ℝ) ^ p / 2) (2 * 2 ^ p)
    · have hq : ((2:ℝ) ^ p / 2) ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (by positivity) hm.1 2
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      rw [mul_assoc,inv_mul_eq_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith
    · rw [h.piece_support p hm,norm_zero,mul_zero,mul_zero]
  have hm : AEStronglyMeasurable (bandPiece ψ f p) volume := by
    have hc : AEStronglyMeasurable (fun ξ : Space => ((‖ξ‖:ℂ) ^ 2)⁻¹) volume :=
      ((Complex.measurable_ofReal.comp measurable_norm).pow_const 2).inv.aestronglyMeasurable
    refine (hc.mul hw.1).congr ?_
    have h₀ : ∀ᵐ ξ : Space, ξ ≠ 0 := by simp [ae_iff]
    filter_upwards [h₀] with ξ hξ
    have hn : ((‖ξ‖:ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ))
    change ((‖ξ‖:ℂ) ^ 2)⁻¹ * ((‖ξ‖:ℂ) ^ 2 * bandPiece ψ f p ξ) = _
    rw [inv_mul_cancel_left₀ hn]
  exact ⟨hw.of_le_mul hm (.of_forall hb),eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall hb) 2⟩

/-- The band belongs to the class of the spectral data. -/
theorem piece_annular : Annular (bandPiece ψ f p) := by
  have hp : (0:ℝ) < 2 ^ p := zpow_pos two_pos p
  refine .congr ((radialPower_annular hp (h.piece_norm p hf).1
    (.of_forall fun ξ hξ => h.piece_support p hξ) 0).1) (.of_forall fun ξ => ?_)
  rw [radialPower,pow_zero,one_mul]

end BandPartition

/-- The cutoff in the proof of the estimate for the high bands, one fixed function. -/
def bandCutoff : ℝ → ℝ := exists_auxiliary.choose

/-- The constant `C = 4 max(C_S,C_L')` as a function of `C_W`, `η_*`, `C_in`, `Kη`, `C_H`, `C₄`. -/
def bandConstant (CW η CI N CH C₄ : ℝ≥0) : ℝ :=
  4 * max (annularHigh (60 * ⟨π,Real.pi_pos.le⟩) (firstRate CW CI N)
      (secondRate CW CI N CH + 4 * graphRate CW η CI) 2 C₄ bandCutoff)
    (annularLow (firstRate CW CI N) (secondRate CW CI N CH + 2 * graphRate CW η CI) 2 C₄)

theorem bandConstant_pos (CW η CI N CH C₄ : ℝ≥0) : 0 < bandConstant CW η CI N CH C₄ :=
  mul_pos four_pos (lt_max_of_lt_left (one_pos.trans_le (le_max_left _ _)))

private theorem rescale {c C μ a e : ℝ} {x y b : ℝ≥0∞} (hμ : 0 < μ) (hc : 0 ≤ c) (hC : 4 * c ≤ C)
    (he : a - 2 = e) (h₁ : x ≤ ENNReal.ofReal (c * μ ^ a) * y)
    (h₂ : y ≤ ENNReal.ofReal (4 * (μ ^ 2)⁻¹) * b) : x ≤ ENNReal.ofReal (C * μ ^ e) * b := by
  refine (h₁.trans (mul_le_mul_right h₂ _)).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← he,Real.rpow_sub hμ,Real.rpow_two]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  calc c * μ ^ a * (4 * (μ ^ 2)⁻¹) = 4 * c * (μ ^ a / μ ^ 2) := by ring
    _ ≤ C * (μ ^ a / μ ^ 2) := mul_le_mul_of_nonneg_right hC (by positivity)

universe w

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {S : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]

/-- The conditions of the theorem on one branch, with the finite constants `C_in`, `N = Kη`, `C_H`
and `C₄`. -/
structure BandInputs (h : Atoms.FramedSlab g J t 0 S o) (D : Data S) (Ψ : M → D.full.J × Space)
    (σ : Sign) (U : Phase A₄ g t σ.val (slabPhase D Ψ σ)) (CI N CH C₄ : ℝ≥0) : Prop where
  /-- (I1) -/
  first : Inputs.I1 h (slabPhase D Ψ σ) CI
  /-- (I2) -/
  second : Inputs.I2 h (slabPhase D Ψ σ) CI
  /-- The initial values are in `Ḣ¹(dx) × L²(dx)`. -/
  initial : InitialClass D σ
  /-- Item 1. The phase `v_σ = σu_σ` satisfies (D1)–(D5) and is δ-aligned. -/
  dispersion : ∃ ε δ : ℝ, 0 ≤ ε ∧ ε ≤ 1/800 ∧ 0 < δ ∧ δ ≤ 1/50 ∧
    (U.family h.slab.timeSlab).D1 J.carrier ∧ (U.family h.slab.timeSlab).D2 J.carrier ε ∧
    (U.family h.slab.timeSlab).D3 J.carrier ε ∧ (U.family h.slab.timeSlab).D4 J.carrier ε ∧
    (U.family h.slab.timeSlab).D5 J.carrier ∧
    Dispersive.Aligned (U.family h.slab.timeSlab) J.carrier δ
  /-- Item 2, (Ht) with the supremum at most `C_H`. -/
  trace : Inputs.hessianTrace h U ≤ CH
  /-- Item 2, (H4). -/
  fourth : Inputs.H4 h U C₄
  /-- Item 3 for `□S_σf`. -/
  source : Inputs.Er1 h (slabPhase D Ψ σ) N
  /-- Item 3 for `d□S_σf`. -/
  source_differential : Inputs.Er2 h (slabPhase D Ψ σ) N

namespace NormalLabels

variable {h : Atoms.FramedSlab g J t 0 S o} {D : Data S} {Ψ : M ≃ₜ D.full.J × Space}
    (L : NormalLabels h D.toFramed Ψ) {Λ K ε m η : ℝ} (hW : WaveData D Λ K ε m η) {σ : Sign}
    {U : Phase A₄ g t σ.val (slabPhase D Ψ σ)} {CI N CH C₄ : ℝ≥0}
    (H : BandInputs h D Ψ σ U CI N CH C₄) {ψ : ℝ → ℝ} (hψ : BandPartition ψ) {f : Space → ℂ}
    (hf : MemLp (radialPower 2 f) 2 volume) (p : ℤ)
include L hW H hψ hf

omit [MeasurableSpace M] [BorelSpace M] L hW H in
/-- The first and second spatial derivatives of the half-wave of a band are continuous arrays. -/
theorem band_continuous (U : Phase A₄ g t σ.val (slabPhase D Ψ σ)) :
    let Φ := wave (slabPhase D Ψ σ) (bandPiece ψ f p)
    Continuous (spatialD h.setting Φ) ∧ Continuous (secondD h.setting Φ) := by
  have hann := hψ.piece_annular p hf
  have h₁ (α : Fin 4) := U.frame_continuous h.setting α
  constructor
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    rw [partialD_wave h.setting U.smooth (hann.moment 1) i.succ]
    exact continuous_const.mul (U.power_continuous hann (h₁ i.succ) 1)
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
    have he := funext fun q => secondD_wave h.setting U.smooth (hann.moment 2) a.1 a.2 q
    exact (continuous_congr fun q => congrFun he q).mpr
      ((continuous_const.mul (U.power_continuous hann (U.hessian_continuous h.setting a.1 a.2)
        1)).sub (U.power_continuous hann ((h₁ a.1.succ).mul (h₁ a.2.succ)) 2))

/-- The estimates over all times of the slab. -/
theorem band_bounds :
    let C := bandConstant (waveConstant K) η.toNNReal CI N CH C₄
    let Φ := wave (slabPhase D Ψ σ) (bandPiece ψ f p)
    let μ : ℝ := (2:ℝ) ^ p
    let b := spectralNorm (radialPower 2 (bandPiece ψ f p))
    b < ⊤ ∧
      MemLp (spatialD h.setting Φ) 4 h.slab.spaceVolume ∧
      MemLp (secondD h.setting Φ) 4 h.slab.spaceVolume ∧
      (0 ≤ p → spaceNorm h 4 (spatialD h.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (-(1/2):ℝ)) * b ∧
        spaceNorm h 4 (secondD h.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (1/2:ℝ)) * b) ∧
      (p < 0 → spaceNorm h 4 (spatialD h.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (-(1/4):ℝ)) * b ∧
        spaceNorm h 4 (secondD h.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (1/4:ℝ)) * b ∧
        mixedNorm h 2 7 (spatialD h.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (1/14:ℝ)) * b) := by
  intro C Φ μ b
  have hμ : 0 < μ := zpow_pos two_pos p
  obtain ⟨hg,hn⟩ := hψ.piece_norm p hf
  have hs : ∀ᵐ ξ, ‖ξ‖ ∉ Icc (μ/2) (2*μ) → bandPiece ψ f p ξ = 0 :=
    .of_forall fun ξ hξ => hψ.piece_support p hξ
  obtain ⟨ε',δ,h₀,hε,-,hδ,H₁,H₂,H₃,H₄,H₅,hal⟩ := H.dispersion
  obtain ⟨hA,hD⟩ := Strichartz.dispersion h U h₀ hε hδ H₁ H₂ H₃ H₄ H₅ hal
  have E₁ := (L.first_symbol hW H.initial H.first H.source).spatial
  refine ⟨(hψ.piece_weight p hf).2,?_⟩
  rcases le_or_gt 0 p with hp | hp
  · obtain ⟨j,hj⟩ := Int.eq_ofNat_of_zero_le hp
    have hj' : μ = (2:ℝ) ^ j := by
      change (2:ℝ) ^ p = _
      rw [hj,zpow_natCast]
    have E₂ := L.symbol_high hW H.initial H.first H.source H.second H.source_differential U hA
      H.trace j
    have R := annular_high h U hA H.fourth E₁ hg exists_auxiliary.choose_spec hD j E₂
      (by rw [← hj']; exact hs)
    rw [← hj'] at R
    have hc : 4 * _ ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) four_pos.le
    exact ⟨R.1,R.2.1,fun _ => ⟨rescale hμ (zero_le_one.trans (le_max_left _ _)) hc (by norm_num)
      R.2.2.1 hn,rescale hμ (zero_le_one.trans (le_max_left _ _)) hc (by norm_num) R.2.2.2 hn⟩,
      fun hn => absurd hn hp.not_gt⟩
  · have hμ₁ : μ ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hp.le
    have E₂ := L.symbol_low hW H.initial H.first H.source H.second H.source_differential U hA
      H.trace hμ hμ₁
    have R := annular_low h U hA H.fourth E₁ hg hμ E₂ hs
    have hc : 4 * _ ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) four_pos.le
    have hz : 0 ≤ annularLow (firstRate (waveConstant K) CI N)
        (secondRate (waveConstant K) CI N CH + 2 * graphRate (waveConstant K) η.toNNReal CI) 2 C₄ :=
      zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))
    exact ⟨R.1,R.2.1,fun hn => absurd hp hn.not_gt,fun _ => ⟨rescale hμ hz hc (by norm_num)
      R.2.2.1 hn,rescale hμ hz hc (by norm_num) R.2.2.2.1 hn,
        rescale hμ hz hc (by norm_num) R.2.2.2.2 hn⟩⟩

/-- **Theorem** `st:a20-fixed-bands:estimates`. Let T be a Lebesgue measurable set of times in
`[0,S]` and B any Borel subset of `[0,S]` equal to T up to a null set, which exists. The arrays of
first and second derivatives of the half-wave of the band p are continuous, belong to `L⁴` over the
times B, and satisfy the bounds with the common constant C, where `μ = 2^p` and `b = ‖λ²f_p‖₂`. For
negative p the first derivatives are also bounded in `L²(B;L⁷(Σ_t))`. -/
theorem band_estimates {T : Set ℝ} (hT : NullMeasurableSet T volume) (hs : T ⊆ Icc 0 S) :
    let C := bandConstant (waveConstant K) η.toNNReal CI N CH C₄
    let Φ := wave (slabPhase D Ψ σ) (bandPiece ψ f p)
    let μ : ℝ := (2:ℝ) ^ p
    let b := spectralNorm (radialPower 2 (bandPiece ψ f p))
    0 < C ∧ b < ⊤ ∧ Continuous (spatialD h.setting Φ) ∧ Continuous (secondD h.setting Φ) ∧
      (∃ B ⊆ Icc 0 S, MeasurableSet B ∧ B =ᵐ[volume] T) ∧
      ∀ B ⊆ Icc 0 S, MeasurableSet B → B =ᵐ[volume] T →
        MemLp (spatialD h.setting Φ) 4 (h.slab.spaceVolume.restrict (t ⁻¹' B)) ∧
        MemLp (secondD h.setting Φ) 4 (h.slab.spaceVolume.restrict (t ⁻¹' B)) ∧
        (0 ≤ p →
          windowNorm h B 4 (spatialD h.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (-(1/2):ℝ)) * b ∧
          windowNorm h B 4 (secondD h.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (1/2:ℝ)) * b) ∧
        (p < 0 →
          windowNorm h B 4 (spatialD h.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (-(1/4):ℝ)) * b ∧
          windowNorm h B 4 (secondD h.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (1/4:ℝ)) * b ∧
          windowMixed h B 2 7 (spatialD h.setting Φ) ≤ ENNReal.ofReal (C * μ ^ (1/14:ℝ)) * b) := by
  intro C Φ μ b
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := L.band_bounds hW H hψ hf p
  obtain ⟨c₁,c₂⟩ := band_continuous (h := h) hψ hf p U
  have hJ : J.carrier = Icc 0 S := h.slab.interval
  obtain ⟨B,hB,hm,he,-⟩ := time_restriction h hT (hJ ▸ hs) 4 2 7 (spatialD h.setting Φ)
  refine ⟨bandConstant_pos _ _ _ _ _ _,h₁,c₁,c₂,⟨B,hJ ▸ hB,hm,he⟩,fun B hB _ _ => ?_⟩
  have w₁ := window_bounds h (hJ ▸ hB : B ⊆ J.carrier) 4 2 7 (spatialD h.setting Φ)
  have w₂ := (window_bounds h (hJ ▸ hB : B ⊆ J.carrier) 4 2 7 (secondD h.setting Φ)).1
  exact ⟨h₂.restrict _,h₃.restrict _,fun hp => ⟨w₁.1.trans (h₄ hp).1,w₂.trans (h₄ hp).2⟩,
    fun hp => ⟨w₁.1.trans (h₅ hp).1,w₂.trans (h₅ hp).2.1,w₁.2.1.trans (h₅ hp).2.2⟩⟩

end NormalLabels
end Curvature.Strichartz.FixedFace
