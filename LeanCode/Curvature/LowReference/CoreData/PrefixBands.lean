import Curvature.LowReference.CoreData.BandProduct
import Curvature.LowReference.CoreData.CutInputs
import Curvature.Strategy.PrefixWaves.Data

/-!
# The band estimates of a prepared prefix

Lemma `st:fd180-2:core`, second conclusion. Let an error record for the product and the phases of a
prepared prefix at `(K_R,η)` satisfy `K_R η ≤ 1`. Then the five band estimates of
`st:a20-fixed-bands:estimates` hold for both phases and the common profile of the low choices, for
all bands, all f with `λ²f ∈ L²(dξ)` and all Lebesgue measurable sets of times. The norms over a
Lebesgue measurable set are those over any Borel set which agrees with it up to a null set. The
constant is a function of the low choices alone, so it is chosen before M, `d_*`, ε and the prefix.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal NNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.CapBands

open Aggregation.AssembledError (ErrorRecord)
open Angular (Space Sphere)
open CapCore (recordProduct)
open Initial.Annulus (Parameters)
open NormalRecord (Low Multipliers Prefix PrefixChoices Record WaveChoices WaveRecord)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open ProductSlab (chartOf)
open ProductSlab.FixedPhase (Partition Product weighted)
open Strichartz.FixedFace (bandConstant waveConstant)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] Optical.ReferenceCut.leafCharts Optical.ReferenceCut.leafManifold

section Times

variable {S : ℝ}

/-- The five band estimates with the constant C over the times of a set B, for both signs, all
integer bands and all f with `λ²f ∈ L²(dξ)`. The arrays `dS_σf_p` and `d²S_σf_p` belong to `L⁴(dV)`
over these times, and for negative p the array `dS_σf_p` belongs to `L²(B;L⁷(Σ_t,dμ_t))`. -/
def TimeBands (P : Product S) (ψ : Partition) (C : ℝ) (B : Set ℝ) : Prop :=
  ∀ (σ : Sign) (p : ℤ) (f : Space → ℂ), MemLp (weighted f) 2 volume →
    let v := P.wave σ (ψ.piece f p)
    let b := ψ.mass f p
    let dV := P.vol.restrict (B ×ˢ univ)
    b < ⊤ ∧ MemLp (P.grad v) 4 dV ∧ MemLp (P.grad₂ v) 4 dV ∧
    (0 ≤ p → eLpNorm (P.grad v) 4 dV ≤ ENNReal.ofReal (C * 2 ^ (-(p:ℝ)/2)) * b ∧
      eLpNorm (P.grad₂ v) 4 dV ≤ ENNReal.ofReal (C * 2 ^ ((p:ℝ)/2)) * b) ∧
    (p < 0 → eLpNorm (P.grad v) 4 dV ≤ ENNReal.ofReal (C * 2 ^ (-(p:ℝ)/4)) * b ∧
      eLpNorm (P.grad₂ v) 4 dV ≤ ENNReal.ofReal (C * 2 ^ ((p:ℝ)/4)) * b ∧
      AEMeasurable (P.sliceNorm 7 (P.grad v)) (volume.restrict (B ∩ Icc 0 S)) ∧
      P.mixedOn B 2 7 (P.grad v) ≤ ENNReal.ofReal (C * 2 ^ ((p:ℝ)/14)) * b)

variable {P : Product S} {ψ : Partition} {C : ℝ}

/-- The band bounds on the product give the estimates over every set of times. -/
theorem timeBands (hb : P.Bands ψ C) (B : Set ℝ) : TimeBands P ψ C B := by
  intro σ p f hf v b dV
  obtain ⟨h₁,h₂,h₃⟩ := hb.restrict hf σ p B
  obtain ⟨m₁,m₂⟩ := hb.memLp hf σ p
  refine ⟨ψ.mass_lt hf,m₁.restrict _,m₂.restrict _,fun hp => ?_,fun hp => ?_⟩
  · rw [if_pos hp] at h₁ h₂
    exact ⟨h₁,h₂⟩
  · rw [if_neg hp.not_ge] at h₁ h₂
    exact ⟨h₁,h₂,(hb.memMixed hf σ p hp).1.mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl),h₃ hp⟩

/-- Sets of times which agree up to a null set have the same measures `dV` and `dt`. -/
theorem times_congr {B T : Set ℝ} (h : B =ᵐ[volume] T) :
    P.vol.restrict (B ×ˢ univ) = P.vol.restrict (T ×ˢ univ) ∧
      (volume.restrict (B ∩ Icc 0 S) : Measure ℝ) = volume.restrict (T ∩ Icc 0 S) := by
  refine ⟨Measure.restrict_congr_set ?_,
    Measure.restrict_congr_set (h.inter (ae_eq_refl (Icc 0 S)))⟩
  have hq : Measure.QuasiMeasurePreserving (Prod.fst : Point 3 → ℝ) P.vol volume :=
    Measure.quasiMeasurePreserving_fst.mono_left
      ((P.volumeOn_ac _).trans Measure.absolutelyContinuous_restrict)
  rw [prod_univ,prod_univ]
  exact hq.preimage_ae_eq h

/-- For a Lebesgue measurable set T of times in `[0,S]` there is a Borel subset of `[0,S]` which
agrees with T up to a null set. The estimates hold over T and over every such Borel set, with the
same measures `dV` and `dt`. -/
theorem timeBands_measurable (hb : P.Bands ψ C) {T : Set ℝ} (hT : NullMeasurableSet T volume)
    (hs : T ⊆ Icc 0 S) : (∃ B ⊆ Icc 0 S, MeasurableSet B ∧ B =ᵐ[volume] T) ∧
      TimeBands P ψ C T ∧ ∀ B ⊆ Icc 0 S, MeasurableSet B → B =ᵐ[volume] T →
        TimeBands P ψ C B ∧ P.vol.restrict (B ×ˢ univ) = P.vol.restrict (T ×ˢ univ) ∧
          (volume.restrict (B ∩ Icc 0 S) : Measure ℝ) = volume.restrict (T ∩ Icc 0 S) := by
  obtain ⟨B,hB,hm,he⟩ := hT.exists_measurable_subset_ae_eq
  exact ⟨⟨B,hB.trans hs,hm,he⟩,timeBands hb T,fun B _ _ h => ⟨timeBands hb B,times_congr h⟩⟩

end Times

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

section Record

variable {L : Low p} {w : WaveChoices L} {μ : Multipliers L} {ε : ℝ} {N : Record.{u} μ ε}

/-- The lapse, the metrics, the spatial frame and the phases of the framed product are those of the
record. -/
theorem record_fields (H : WaveRecord w N) (q : N.datum.framed.times × Space) :
    (waveProduct H.wave).n (incl q) = N.datum.framed.n (incl q) ∧
      (waveProduct H.wave).leaf (incl q) = N.datum.framed.g (incl q) ∧
      (∀ i : Fin 3, ((0:ℝ),(waveProduct H.wave).e i (incl q)) =
        N.datum.framed.e i.succ (incl q)) ∧
      ∀ σ θ, (waveProduct H.wave).u σ θ (incl q) = N.phases.joint σ (q,θ) := by
  let D := N.datum.geometry.labelled
  refine ⟨(D.lapseAt_eq D.full q).trans
      (Strategy.Provisional.WaveFlux.lapse_labels (W := D.full) q),
    (H.wave.cut.whole_leaf (incl q)).trans
      (congrFun (Strategy.PrefixWaves.labelled_leaf N.datum.geometry q.1.property) q.2),
    fun i => ?_,fun σ θ => D.phaseAt_incl σ θ q⟩
  have h₁ : dι q ((D.setting D.full).e i.succ q) = (0,D.leg D.full i q) := by
    rw [D.frame_coordinate D.full i q]
    exact ProductSlab.dι_coordinate _ q
  have h₂ : dι q ((D.setting D.full).e i.succ q) = N.datum.framed.e i.succ (incl q) :=
    (congrArg (dι q) (Strichartz.FixedFace.full_frame D.toFramed q i.succ)).trans
      (N.datum.framed.dι_frame q i.succ)
  exact (congrArg (Prod.mk (0:ℝ)) (D.legAt_apply i (z := incl q) q.1.2)).trans (h₁.symm.trans h₂)

/-- The band bounds of a wave record with an error record at `K_R η ≤ 1`, for every profile. -/
theorem record_bands (H : WaveRecord w N) {K_R : ℝ}
    (E : ErrorRecord (recordProduct N) K_R N.q.η) (hη : K_R * N.q.η ≤ 1) (ψ : Partition) :
    (waveProduct H.wave).Bands ψ (max 1 (bandConstant (waveConstant w.K) w.η.toNNReal (capCost L) 1
      w.CH w.C₄)) := by
  let K := Time.Domain.closedInterval N.uniform.length
  let C := N.uniform.cutting N.uniform.length Subset.rfl
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times)
    Subset.rfl
  letI := TimeCut.leafManifold (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times)
    Subset.rfl
  exact wave_bands (record_labels N) H.wave (fun σ => cut_inputs H E hη σ) ψ

end Record

section Prefix

variable {Q : PrefixChoices p} {M d ε : ℝ}

/-- The constant of the five band estimates of a prefix, `max(1,C)` for the constant C of the band
theorem at `C_in = (2π)^{3/2}C_sel`, `C_W = 10⁶K_W²`, `η_*`, `Kη = 1`, `C_H` and `C₄`. All entries
belong to the low choices. -/
def bandCost (Q : PrefixChoices p) : ℝ :=
  max 1 (bandConstant (waveConstant Q.wave.K) Q.wave.η.toNNReal (capCost Q.low) 1 Q.wave.CH
    Q.wave.C₄)

theorem one_le_bandCost (Q : PrefixChoices p) : 1 ≤ bandCost Q := le_max_left _ _

/-- **Lemma** `st:fd180-2:core`, second conclusion. A prefix with an error record for the same
product, phases and `(K_R,η)` with `K_R η ≤ 1` has the five band estimates of
`st:a20-fixed-bands:estimates` for both phases and the profile of the low choices, on the whole
interval and on every Lebesgue measurable set of times. The constant depends on the low choices
only. The first two statements are the bounds of `st:fm163-1:bands` on the framed product of the
wave record, which is the product of the short data for every bound B of `‖dn‖_{L^∞L³}`. -/
theorem prefix_bands (N : Prefix.{u} Q M d ε) {K_R : ℝ}
    (E : ErrorRecord (recordProduct N.record) K_R N.record.q.η)
    (hη : K_R * N.record.q.η ≤ 1) :
    (waveProduct N.optical.wave).Bands Q.low.profile (bandCost Q) ∧
      (∀ {B : ℝ} (h₀ : 0 ≤ B) (hB : N.optical.wave.chart.cut.whole.slope ≤ ENNReal.ofReal B),
        (chartOf N.optical.wave h₀ hB).slab.product.Bands Q.low.profile (bandCost Q)) ∧
      ∀ T ⊆ Icc 0 N.record.S, NullMeasurableSet T volume →
        (∃ B ⊆ Icc 0 N.record.S, MeasurableSet B ∧ B =ᵐ[volume] T) ∧
          TimeBands (waveProduct N.optical.wave) Q.low.profile (bandCost Q) T ∧
          ∀ B ⊆ Icc 0 N.record.S, MeasurableSet B → B =ᵐ[volume] T →
            TimeBands (waveProduct N.optical.wave) Q.low.profile (bandCost Q) B ∧
            (waveProduct N.optical.wave).vol.restrict (B ×ˢ univ) =
              (waveProduct N.optical.wave).vol.restrict (T ×ˢ univ) ∧
            (volume.restrict (B ∩ Icc 0 N.record.S) : Measure ℝ) =
              volume.restrict (T ∩ Icc 0 N.record.S) := by
  have hb : (waveProduct N.optical.wave).Bands Q.low.profile (bandCost Q) :=
    record_bands N.optical E hη Q.low.profile
  exact ⟨hb,fun h₀ hB => hb,fun T hs hT => timeBands_measurable hb hT hs⟩

/-- The same with the order of the choices. The constant is chosen after the low choices and `K_R`,
before M, `d_*`, ε, the length, the datum and the error record. -/
theorem exists_prefix_bands (Q : PrefixChoices p) (K_R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {M d ε : ℝ} (N : Prefix.{u} Q M d ε),
      ErrorRecord (recordProduct N.record) K_R N.record.q.η → K_R * N.record.q.η ≤ 1 →
        (waveProduct N.optical.wave).Bands Q.low.profile C ∧
          ∀ T ⊆ Icc 0 N.record.S, NullMeasurableSet T volume →
            TimeBands (waveProduct N.optical.wave) Q.low.profile C T :=
  ⟨bandCost Q,one_le_bandCost Q,fun N E hη =>
    ⟨(prefix_bands N E hη).1,fun T hs hT => ((prefix_bands N E hη).2.2 T hs hT).2.1⟩⟩

end Prefix

end Curvature.LowReference.CapBands
