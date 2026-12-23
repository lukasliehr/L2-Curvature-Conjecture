import Curvature.Aggregation.AssembledError.Sources
import Curvature.LowReference.CoreData.Cap
import Curvature.LowReference.CoreData.LabelNorms
import Curvature.Strategy.WaveSource.Source
import Curvature.Strichartz.FixedFace.LabelEnergy

/-!
# The residual of the half-waves from the error record

For step 3 of `st:fd180-2:core`. On the labelled product the classical wave operator of `S_σf` is
the error `R_σf` of the record, and the length of its spatial frame derivatives is at most the
observer length of the differential of the error. Hence the record gives, for one sign,
`‖□S_σf‖ ≤ K_R η‖λf‖₂` and `‖□S_σf‖ + ‖d□S_σf‖ ≤ K_R η‖λ²f‖₂` in `L²(dV)`, and on smooth core pairs
`‖□Ph‖ + ‖d□Ph‖ ≤ √2 K_R η‖λh‖₂`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.CapCore

open Aggregation.AssembledError (ErrorRecord PhaseProduct box_combine cutVolume_full
  halfWave_regular regular_combine slabVolume_mem spatialLength spatialNorm)
open Angular (Space)
open Angular.Frequency (Sign)
open Optical.AngularGeometry.NormalSlab (diff)
open Optical.Lapse (slab)
open Optical.NormalData (Event minus plus)
open Optical.NormalizedPhase.Interval
open Optical.PhaseSlab (slabVolume)
open Optical.SlabCalculus (Regular)
open ProductSlab (gradLen herm)
open ProductSlab.FixedPhase (radial radial_sum)
open ProductSlab.Impulse (SmoothPair component halfWave spectralWeight sum_sign)
open Strategy.Provisional (Geometry)
open Strichartz (Annular Coefficients boxD radialPower spatialD spectralNorm wave)
open Strichartz.FixedFace (SmoothParts jointPhase radialPower_class strip_parts)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S d : ℝ} (G : Geometry S d) (hn : ∀ t ∈ Icc 0 S, ∀ x, G.n (t,x) ∈ Icc (1/2 : ℝ) 1)

/-- The normal slab of a geometry with its two phases as the product of the error record. -/
abbrev phaseProduct : PhaseProduct S := PhaseProduct.ofPair G.phases G.time hn

theorem cut_zero : (phaseProduct G hn).cut 0 = slabVolume G.product :=
  cutVolume_full G.product (J := G.times) Subset.rfl

theorem cut_volume : Aggregation.AssembledError.cutVolume (phaseProduct G hn).slab 0 S =
    slabVolume G.product := cut_zero G hn

section Operators

/-- `□S_σf` is the error of the record. -/
theorem box_error (σ : Sign) {f : Space → ℂ} (hf : Annular f) :
    boxD (G.labelled.setting G.labelled.full) (wave (jointPhase G.labelled σ) f) =
      (phaseProduct G hn).error σ f ∘ incl := funext (Strategy.WaveSource.box_wave G σ hf)

variable {f : Space → ℂ × ℂ} (hf : SmoothPair f)
include hf

/-- `□Ph` is the signed sum of the errors of `λ⁻¹h_σ`. -/
theorem box_halfWave_error :
    boxD (G.labelled.setting G.labelled.full) (halfWave G.labelled.phaseAt f ∘ incl) =
      (fun p => ∑ σ, (phaseProduct G hn).error σ (amplitude f σ) p) ∘ incl := by
  let v (σ : Sign) : Event → ℂ := (phaseProduct G hn).wave σ (amplitude f σ)
  have ha (σ : Sign) : Annular (amplitude f σ) := hf.annular σ
  have hr (σ : Sign) : Regular Space G.times 2 (v σ) :=
    halfWave_regular (J := G.times) (E := Space) (G.phases.smooth σ) (ha σ) 2
  have hs (σ : Sign) : ContDiffOn ℝ ∞ (v σ) (Optical.Slab.side G.times.carrier Space) :=
    Strategy.WaveSource.wave_contDiff G σ (ha σ)
  let F : Event → ℂ := fun p => 1 * v plus p + 1 * v minus p
  have hF : ContDiffOn ℝ ∞ F (Optical.Slab.side G.times.carrier Space) :=
    (contDiffOn_const.mul (hs plus)).add (contDiffOn_const.mul (hs minus))
  have he : (halfWave G.labelled.phaseAt f ∘ incl : G.labelled.full.J × Space → ℂ) =
      F ∘ incl := by
    rw [halfWave_two]
    funext q
    change _ = 1 * v plus (incl q) + 1 * v minus (incl q)
    rw [one_mul,one_mul,Strategy.WaveSource.wave_labels,Strategy.WaveSource.wave_labels]
    rfl
  funext q
  have hq : (incl q).1 ∈ G.times.carrier := q.1.property
  have hc := box_combine G.product (hr plus) (hr minus) 1 1 hq
  have key (L : ℂ →L[ℝ] ℝ) : (G.labelled.setting G.labelled.full).box
      (fun q => L ((F ∘ incl) q)) q = L (Optical.SlabCalculus.box G.product F (incl q)) :=
    (Strategy.WaveSource.box_labels G (W := G.labelled.full) (L.contDiff.comp_contDiffOn hF)
      Subset.rfl q).trans (Optical.SlabCalculus.box_linear G.product
        (regular_combine (hr plus) (hr minus) 1 1) L hq)
  have h₁ : boxD (G.labelled.setting G.labelled.full) (F ∘ incl) q =
      Optical.SlabCalculus.box G.product F (incl q) :=
    Complex.ext (key Complex.reCLM) (key Complex.imCLM)
  rw [he,h₁,Function.comp_apply,sum_sign]
  refine hc.trans ?_
  rw [one_mul,one_mul]
  rfl

end Operators

section Weights

/-- `λ²λ⁻¹h_σ = λh_σ`, also at the origin. -/
theorem radial_amplitude (f : Space → ℂ × ℂ) (σ : Sign) :
    radialPower 2 (amplitude f σ) = fun ξ => (‖ξ‖:ℂ) * component (f ξ) σ := by
  funext ξ
  rw [radialPower,amplitude,← mul_assoc]
  congr 1
  rcases eq_or_ne ((‖ξ‖:ℂ)) 0 with h | h
  · rw [h,inv_zero,mul_zero]
  · field_simp

/-- The Euclidean sum of the two spectral norms of `λ²λ⁻¹h_σ` is `‖λh‖₂`. -/
theorem weight_amplitude {c : Coefficients} {f : Space → ℂ × ℂ} (hc : c =ᵐ[volume] f) :
    (∑ σ, spectralNorm (radialPower 2 (amplitude f σ)) ^ 2) ^ (1/2 : ℝ) = spectralWeight c := by
  have h (σ : Sign) : spectralNorm (radialPower 2 (amplitude f σ)) =
      eLpNorm (radial c σ) 2 volume := by
    rw [spectralNorm,radial_amplitude]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hc] with ξ hξ
    rw [radial,hξ]
  simp only [h]
  rw [radial_sum,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

end Weights

section Single

variable {G hn} {K η : ℝ} (E : ErrorRecord (phaseProduct G hn) K η) (σ : Sign) {f : Space → ℂ}
  (hf : Annular f)
include E hf

/-- `‖□S_σf‖_{L²(dV)} ≤ K_R η‖λf‖₂`. -/
theorem residual_first : G.labelled.total G.labelled.full 2
    (boxD (G.labelled.setting G.labelled.full) (wave (jointPhase G.labelled σ) f)) ≤
      ENNReal.ofReal (K * η) * spectralNorm (radialPower 1 f) := by
  have h := E.first 0 ⟨le_rfl,G.length.le⟩ σ f hf
  rw [cut_zero] at h
  rw [box_error G hn σ hf,total_labels]
  exact h

/-- `‖□S_σf‖_{L²(dV)} + ‖d□S_σf‖_{L²(dV)} ≤ K_R η‖λ²f‖₂` for the spatial differential d. -/
theorem residual_second : G.labelled.total G.labelled.full 2
      (boxD (G.labelled.setting G.labelled.full) (wave (jointPhase G.labelled σ) f)) +
    G.labelled.total G.labelled.full 2 (spatialD (G.labelled.setting G.labelled.full)
      (boxD (G.labelled.setting G.labelled.full) (wave (jointPhase G.labelled σ) f))) ≤
      ENNReal.ofReal (K * η) * spectralNorm (radialPower 2 f) := by
  have h := ((phaseProduct G hn).pairNorm_spatial 0 ((phaseProduct G hn).error σ f)
    ((phaseProduct G hn).errorDiff σ f)).trans (E.second 0 ⟨le_rfl,G.length.le⟩ σ f hf)
  have hs : ContDiffOn ℝ ∞ ((phaseProduct G hn).error σ f) (slab S) :=
    (phaseProduct G hn).error_smooth hf
  rw [cut_zero] at h
  rw [box_error G hn σ hf]
  refine le_trans (add_le_add (total_labels G 2 _).le ?_) h
  refine le_of_eq ?_
  refine Eq.trans (eLpNorm_norm _).symm ?_
  rw [spatialNorm,cut_volume G hn]
  refine Eq.trans ?_ (total_labels G 2 _)
  exact congrArg (fun F => eLpNorm F 2 (G.labelled.vol G.labelled.full))
    (funext (spatial_labels G hs))

end Single

section Pair

variable {G hn} {K η : ℝ} (E : ErrorRecord (phaseProduct G hn) K η)
include E

/-- **Lemma** `st:fd180-2:core`, step 3. The residual conditions of the core at `α = √2 K_R η`. -/
theorem residual_bound : ResidualBound G.labelled (√2 * (K * η)) := by
  intro c f hf hc
  let P := phaseProduct G hn
  let Y : Event → ℂ := fun p => ∑ σ, P.error σ (amplitude f σ) p
  have ha (σ : Sign) : Annular (amplitude f σ) := hf.annular σ
  have hs : ContDiffOn ℝ ∞ Y (slab S) := ContDiffOn.sum fun σ _ => P.error_smooth (ha σ)
  have hz : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,G.length.le⟩
  rw [box_halfWave_error G hn hf]
  constructor
  · refine class_labels G 2 ⟨?_,?_⟩
    · have h := Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset Sign)
        fun σ _ => P.error_measurable (σ := σ) (ha σ) 0
      rwa [cut_zero] at h
    · have h := E.first_sum 0 hz (fun σ => amplitude f σ) ha
      rw [cut_zero] at h
      refine h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.sum_lt_top.mpr fun σ _ => ?_).ne
      exact ENNReal.pow_lt_top (radialPower_class (ha σ) 1).memLp.2
  · have h := (P.pairNorm_spatial 0 Y fun p => ∑ σ, P.errorDiff σ (amplitude f σ) p).trans
      (E.second_sum 0 hz (fun σ => amplitude f σ) ha)
    rw [weight_amplitude hc] at h
    have hp : SmoothParts A (Y ∘ incl : G.labelled.full.J × Space → ℂ) :=
      strip_parts (W := G.labelled.full) hs
    have e₁ : herm (gradLen (G.labelled.setting G.labelled.full))
        (Y ∘ incl : G.labelled.full.J × Space → ℂ) =
          (fun p => spatialLength G.product p
            ((diff (E := Space) G.times Y p).comp (.inr ℝ ℝ Space))) ∘ incl :=
      funext fun q => (hp.spatial_norm (G.labelled.setting G.labelled.full) q).symm.trans
        (spatial_labels G hs q)
    have e₂ : (fun p => spatialLength G.product p
          ((diff (E := Space) G.times Y p).comp (.inr ℝ ℝ Space))) =ᵐ[slabVolume G.product]
        fun p => spatialLength G.product p
          ((∑ σ, P.errorDiff σ (amplitude f σ) p).comp (.inr ℝ ℝ Space)) := by
      filter_upwards [slabVolume_mem G.product] with p hp
      have hq : p ∈ slab S := ⟨hp,mem_univ _⟩
      have h₁ : diff (E := Space) G.times Y p = ∑ σ, P.errorDiff σ (amplitude f σ) p :=
        fderivWithin_fun_sum (G.unique p hq) fun σ _ =>
          ((P.error_smooth (ha σ)) p hq).differentiableWithinAt (by simp)
      rw [h₁]
    rw [e₁,total_labels,eLpNorm_congr_ae e₂]
    refine le_trans ?_ (le_add_self.trans h)
    rw [spatialNorm,cut_volume G hn]
    exact le_rfl

end Pair

end Curvature.LowReference.CapCore
