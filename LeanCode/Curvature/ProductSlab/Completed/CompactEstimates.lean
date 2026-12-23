import Curvature.ProductSlab.Completed.StripTests

/-!
# Estimates for within-strip smooth waves

Lemma `st:fd160-1:compact-estimates`. A complex function which is smooth on the closed strip and
supported in one fixed ball is a test on the whole window, so the energy theorem applies to it
directly. The bound of the multiplied second time derivative follows by applying the weighted
splitting to both parts, and the weighted estimate by adding the two homogeneous bounds.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (Test)
open Optical.NormalizedPhase.Interval
open Restart.Completed (Square)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

theorem ofReal_double {x : ℝ} : 2 * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := by
  rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]

/-- The two homogeneous bounds combined with a weight between the threshold and 1. -/
theorem weighted_combine {Y Z d j z c e t : ℝ≥0∞} (h₁ : Y ≤ c * (d + j + e * z))
    (h₂ : Z ≤ c * (z + d + j)) (he : e ≤ t) (ht : t ≤ 1) :
    2 * Y + t * Z ≤ 3 * c * (d + j + t * z) := by
  have k₁ : 2 * Y ≤ 2 * (c * (d + j + t * z)) := by
    gcongr
    exact h₁.trans (by gcongr)
  have k₂ : t * Z ≤ c * (d + j + t * z) := by
    calc t * Z ≤ t * (c * (z + d + j)) := by gcongr
      _ = c * (t * (d + j) + t * z) := by ring
      _ ≤ c * (1 * (d + j) + t * z) := by gcongr
      _ = c * (d + j + t * z) := by rw [one_mul]
  calc 2 * Y + t * Z ≤ 2 * (c * (d + j + t * z)) + c * (d + j + t * z) := add_le_add k₁ k₂
    _ = 3 * c * (d + j + t * z) := by ring

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ}

theorem CommonChart.half (hc : CommonChart D W Λ K ε M η) : K * (K * (M * ε)) ≤ 1 / 2 := by
  have hK := hc.cut.one_le
  have h₁ : K * (M * ε) ≤ (40 * K * C₁ K)⁻¹ :=
    (le_max_left _ _).trans (hc.threshold.trans hc.small)
  have h₂ : 1 ≤ C₁ K := by
    rw [C₁]
    nlinarith
  calc K * (K * (M * ε)) ≤ K * (40 * K * C₁ K)⁻¹ := by gcongr
    _ = (40 * C₁ K)⁻¹ := by field_simp
    _ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith

/-- The bound of the multiplied second time derivative. -/
theorem CommonChart.acceleration (hc : CommonChart D W Λ K ε M η) {φ : W.J × Space → ℂ}
    (hφ : Tests A φ) : D.accTotal W φ ≤ ENNReal.ofReal (8 * (K * (M * ε))) * D.Y W φ +
      ENNReal.ofReal (2 * √2 * (K * (M * ε)) * K) * D.JF W φ := by
  have hp := norm_parts D W hφ
  have hr {f : W.J × Space → ℝ} (hf : Test A f) := (accTotal_real (D := D) f).trans_le
    (Framed.weighted_splitting hc.sobolev hc.coefficients hc.cut.one_le hc.cut.lapse hc.half hf).2
  refine (hp.acc.double ((hp.Y.mul _).add (hp.JF.mul _)) (hr hφ.1) (hr hφ.2)).trans_eq ?_
  rw [mul_add,← mul_assoc 2 (ENNReal.ofReal _) (D.Y W φ),
    ← mul_assoc 2 (ENNReal.ofReal _) (D.JF W φ),ofReal_double,ofReal_double]
  congr 3 <;> ring

/-- The weighted estimate for the data at every time, with either gradient norm of the source. -/
theorem CommonChart.weighted (hc : CommonChart D W Λ K ε M η) {φ : W.J × Space → ℂ}
    (hφ : Tests A φ) (s : W.J) {θ : ℝ} (h₁ : η ≤ θ) (h₂ : θ ≤ 1) :
    (⨆ t, D.D₂ W φ t + ENNReal.ofReal θ * D.gradNorm W φ t) ≤
        ENNReal.ofReal (3 * chartConstant K) *
          (D.D₂ W φ s + D.JF W φ + ENNReal.ofReal θ * D.Z₀ W φ s) ∧
      (⨆ t, D.D₂ W φ t + ENNReal.ofReal θ * D.gradNorm W φ t) ≤
        ENNReal.ofReal (3 * chartConstant K) *
          (D.D₂ W φ s + D.BF W φ + ENNReal.ofReal θ * D.Z₀ W φ s) := by
  obtain ⟨_,hb,hh,_⟩ := hc.energy hφ
  have hs : (⨆ t, D.D₂ W φ t + ENNReal.ofReal θ * D.gradNorm W φ t) ≤
      2 * D.Y W φ + ENNReal.ofReal θ * D.Z W φ := by
    refine iSup_le fun t => add_le_add ?_ (by gcongr; exact le_iSup (D.gradNorm W φ) t)
    have hy : D.secondNorm W φ t + D.gradTimeNorm W φ t ≤ D.Y W φ :=
      (le_iSup (fun t => D.secondNorm W φ t + D.gradTimeNorm W φ t) t).trans le_self_add
    have h₃ : D.hessNorm W φ t ≤ 2 * D.secondNorm W φ t := by
      have h := mul_le_mul_right (hh t).1 2
      rwa [← mul_assoc,ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,one_mul] at h
    calc D.D₂ W φ t ≤ 2 * D.secondNorm W φ t + 2 * D.gradTimeNorm W φ t :=
          add_le_add h₃ (le_mul_of_one_le_left zero_le one_le_two)
      _ = 2 * (D.secondNorm W φ t + D.gradTimeNorm W φ t) := (mul_add _ _ _).symm
      _ ≤ 2 * D.Y W φ := by gcongr
  have hθ : ENNReal.ofReal θ ≤ 1 := ENNReal.ofReal_le_one.mpr h₂
  have he : ENNReal.ofReal η ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal h₁
  have hk : ENNReal.ofReal (3 * chartConstant K) = 3 * ENNReal.ofReal (chartConstant K) := by
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  rw [hk]
  exact ⟨hs.trans (weighted_combine (hb s).homogeneous.1 (hb s).homogeneous.2 he hθ),
    hs.trans (weighted_combine (hb s).homogeneous_time.1 (hb s).homogeneous_time.2 he hθ)⟩

/-- The mixed norm of the source is the geometric norm of its class. -/
theorem source_norm {φ : W.J × Space → ℂ} {F : ℝ → Square ℂ}
    (hF : ∀ᵐ t ∂stripTime W.a W.b, ∀ ht : t ∈ Icc W.a W.b,
      (fun x => complexBox (D.setting W) φ (⟨t,ht⟩,x)) =ᵐ[volume] F t) :
    D.sourceMixed W φ = D.sumNorm W F := by
  let f : ℝ × Space → ℂ := fun z =>
    if h : z.1 ∈ Icc W.a W.b then complexBox (D.setting W) φ (⟨z.1,h⟩,z.2) else 0
  have hf : ∀ q : W.J × Space, f (incl q) = complexBox (D.setting W) φ q := fun q => dif_pos q.1.2
  have h : ∀ᵐ t ∂stripTime W.a W.b, (fun x => f (t,x)) =ᵐ[volume] F t := by
    filter_upwards [hF,ae_restrict_mem measurableSet_Icc] with t ht hm
    refine EventuallyEq.trans (.of_eq (funext fun x => dif_pos hm)) (ht hm)
  rw [Framed.sumNorm_eq _ _ h]
  unfold Framed.sourceMixed Framed.mixed
  congr 1
  funext t
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  rw [Function.comp_apply,hf,Framed.complexBox_norm,Real.norm_of_nonneg (herm_nonneg _ _ _)]

/-- Lemma `st:fd160-1:compact-estimates`, on the full window and at every cap. The first forcing
norm is the geometric norm of the source as an integrable curve of square integrable classes. -/
theorem CommonChart.compact_estimates (hc : CommonChart D W Λ K ε M η) {f : ℝ × Space → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Icc W.a W.b ×ˢ univ)) {R : ℝ}
    (hR : ∀ t ∈ Icc W.a W.b, ∀ x, R < ‖x‖ → f (t,x) = 0) :
    let φ : W.J × Space → ℂ := f ∘ incl
    Tests A φ ∧ FiniteNorms D W φ ∧
    (∀ F : ℝ → Square ℂ, (∀ᵐ t ∂stripTime W.a W.b, ∀ ht : t ∈ Icc W.a W.b,
      (fun x => complexBox (D.setting W) φ (⟨t,ht⟩,x)) =ᵐ[volume] F t) →
        D.sourceMixed W φ = D.sumNorm W F) ∧
    (∀ s, EnergyBounds D W (chartConstant K) η φ s) ∧
    (∀ t, 2⁻¹ * D.hessNorm W φ t ≤ D.secondNorm W φ t ∧
      D.secondNorm W φ t ≤ 2 * D.hessNorm W φ t) ∧
    D.accTotal W φ ≤ ENNReal.ofReal (8 * (K * (M * ε))) * D.Y W φ +
      ENNReal.ofReal (2 * √2 * (K * (M * ε)) * K) * D.JF W φ ∧
    ∀ (s : W.J) (θ : ℝ), η ≤ θ → θ ≤ 1 →
      (⨆ t, D.D₂ W φ t + ENNReal.ofReal θ * D.gradNorm W φ t) ≤
        ENNReal.ofReal (3 * chartConstant K) *
          (D.D₂ W φ s + D.JF W φ + ENNReal.ofReal θ * D.Z₀ W φ s) ∧
      (⨆ t, D.D₂ W φ t + ENNReal.ofReal θ * D.gradNorm W φ t) ≤
        ENNReal.ofReal (3 * chartConstant K) *
          (D.D₂ W φ s + D.BF W φ + ENNReal.ofReal θ * D.Z₀ W φ s) := by
  have hφ := strip_tests hf hR
  exact ⟨hφ,(hc.energy hφ).1,fun F hF => source_norm hF,(hc.energy hφ).2.1,(hc.energy hφ).2.2.1,
    hc.acceleration hφ,fun s θ h₁ h₂ => hc.weighted hφ s h₁ h₂⟩

end Curvature.ProductSlab
