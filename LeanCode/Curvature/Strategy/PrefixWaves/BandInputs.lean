import Curvature.LowReference.CoreData.CutAlignment
import Curvature.Strategy.FaceRecords.Traces
import Curvature.Strategy.PrefixWaves.CapClasses
import Curvature.Strichartz.FixedFace.Bands

/-!
# The conditional band estimates on a prefix

For Step 4 of `st:a28-optical-prefix:main`. On the full cut of the product of prefix inputs the
points `(t,x)` are normal labels. If the phases `v_σ` satisfy (D1)–(D5) at `1/800` and are aligned
at `1/2400` on `[0,S]`, the frame Hessian of `u_σ` obeys (Ht) and (H4) with a number `C`, and the
sources of the annular waves obey the two spectral error bounds with a number `N`, then both phases
satisfy the conditions of `st:a20-fixed-bands:estimates`. The initial bounds hold at
`C_in = (2π)^{3/2}C_sel`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal NNReal Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Strategy.PrefixWaves

open Angular (Space)
open Angular.Frequency (Sign)
open Dispersive (Aligned)
open Initial.Annulus (CutoffInput Parameters)
open LowReference.CapBands (pull_D1 pull_D2 pull_D3 pull_D4 pull_D5 pull_aligned)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Provisional
open Strichartz (Annular boxD radialPower spatialD spectralNorm wave)
open Strichartz.CapTrace (label_inputs)
open Strichartz.FixedFace (BandInputs NormalLabels WaveData cutLabels cut_normalLabels jointPhase
  slabPhase)
open TimeCut (restricted)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] Optical.ReferenceCut.leafCharts Optical.ReferenceCut.leafManifold

local notation "A₀" => Optical.NormalizedPhase.Interval.model

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}
    (I : Inputs P D hs S d z)

/-- The family of the phase `v_σ = σu_σ` on the closed product `[0,S] × ℝ³`. -/
theorem phaseFamily (σ : Sign) : Dispersive.PhaseFamily (V := Space) A₀ I.toFramed.field
    I.toFramed.times (cutClock I.toFramed.times) (fun _ => Space) slice
    I.toFramed.slabMetric.temporal.orientation (fun w => σ.val * I.phases.joint σ w) :=
  (I.phases.strichartz σ).family (PhasePair.time_slab I.toFramed)

/-- (D1)–(D5) at `1/800` and the alignment at `1/2400` for both phases `v_σ` on every interval in
`[0,S]`. -/
def AlignedPhases : Prop := ∀ σ : Sign, ∀ K ⊆ Icc 0 S, K.OrdConnected →
  (phaseFamily I σ).Hypotheses K (1/800) ∧ Aligned (phaseFamily I σ) K (1/2400)

section Cut

variable {Λ : ℝ} (hc : Compared I.toFramed Λ)

/-- The points `(t,x)` of the full cut are normal labels for the labelled product. -/
theorem input_labels :
    let K := Time.Domain.closedInterval (I.uniform hc).length
    let C := (I.uniform hc).cutting (I.uniform hc).length Subset.rfl
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock (I.uniform hc).times) (K := K)
      (J := (I.uniform hc).times) Subset.rfl
    letI := TimeCut.leafManifold (t := cutClock (I.uniform hc).times) (K := K)
      (J := (I.uniform hc).times) Subset.rfl
    NormalLabels ((I.uniform hc).framed_slab (I.uniform hc).length Subset.rfl)
      I.labelled.toFramed (cutLabels (I.uniform hc) I.labelled.toFramed) :=
  cut_normalLabels (I.uniform hc) I.labelled.toFramed fun _ _ => rfl

variable {I}

/-- On the full cut the phase `v_σ = σu_σ` satisfies (D1)–(D5) at `1/800` and is aligned at
`1/2400`. -/
theorem input_dispersion (H : AlignedPhases I) (σ : Sign) :
    let K := Time.Domain.closedInterval (I.uniform hc).length
    let C := (I.uniform hc).cutting (I.uniform hc).length Subset.rfl
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock (I.uniform hc).times) (K := K)
      (J := (I.uniform hc).times) Subset.rfl
    letI := TimeCut.leafManifold (t := cutClock (I.uniform hc).times) (K := K)
      (J := (I.uniform hc).times) Subset.rfl
    let F := (I.uniform hc).framed_slab (I.uniform hc).length Subset.rfl
    ∀ U : Strichartz.Phase (𝓡∂ 4) (C.metric (I.uniform hc).field)
        (restricted (cutClock (I.uniform hc).times) K) σ.val
        (slabPhase I.labelled (cutLabels (I.uniform hc) I.labelled.toFramed) σ),
      (U.family F.slab.timeSlab).D1 K.carrier ∧
      (U.family F.slab.timeSlab).D2 K.carrier (1/800) ∧
      (U.family F.slab.timeSlab).D3 K.carrier (1/800) ∧
      (U.family F.slab.timeSlab).D4 K.carrier (1/800) ∧
      (U.family F.slab.timeSlab).D5 K.carrier ∧
      Aligned (U.family F.slab.timeSlab) K.carrier (1/2400) := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock (I.uniform hc).times) (K := K)
    (J := (I.uniform hc).times) Subset.rfl
  letI := TimeCut.leafManifold (t := cutClock (I.uniform hc).times) (K := K)
    (J := (I.uniform hc).times) Subset.rfl
  intro F U
  let e := C.etale (I.uniform hc).space.slab.dimension
  have h := phaseFamily I σ
  have h' := U.family F.slab.timeSlab
  have hK : K.carrier ⊆ Icc 0 S := Subset.rfl
  obtain ⟨hd,ha⟩ := H σ (Icc 0 S) Subset.rfl ordConnected_Icc
  refine ⟨pull_D1 e (h := h) (h' := h') hK hd.lapse,pull_D2 e (h := h) (h' := h') hK hd.phase,
    pull_D3 e (h := h) (h' := h') hK hd.gram,pull_D4 e (h := h) (h' := h') hK hd.normals,
    pull_D5 (h := h) (h' := h') hK (fun r => ?_) hd.charts,
    pull_aligned e (h := h) (h' := h') hK hd.interval Subset.rfl ha⟩
  let s : (I.uniform hc).times := ⟨r.val,r.property⟩
  refine ⟨s,rfl,(TimeCut.leafDiffeomorph (t := cutClock (I.uniform hc).times) (K := K)
    (J := (I.uniform hc).times) Subset.rfl r).trans (Optical.ReferenceCut.leafDiffeo s),
      fun z => ?_⟩
  exact Prod.ext (Subtype.ext z.property.symm) rfl

end Cut

/-- The two spectral error bounds at the number N for one sign, in the norms of `L²(dV)`. -/
structure ErrorBounds (σ : Sign) (N : ℝ≥0∞) : Prop where
  source : ∀ f : Space → ℂ, Annular f → I.labelled.total I.labelled.full 2
    (boxD (I.labelled.setting I.labelled.full) (wave (jointPhase I.labelled σ) f)) ≤
      N * spectralNorm (radialPower 1 f)
  differential : ∀ f : Space → ℂ, Annular f → I.labelled.total I.labelled.full 2
    (spatialD (I.labelled.setting I.labelled.full)
      (boxD (I.labelled.setting I.labelled.full) (wave (jointPhase I.labelled σ) f))) ≤
        N * spectralNorm (radialPower 2 f)

variable {I}

/-- The conditions of the band theorem on the full cut for the phase `u_σ`. -/
theorem band_inputs {k : RecordConstants} (F : FaceRecords k I) (he : D.d.η.toReal ≤ P.inverse.ε)
    {Λ K₀ ε M η : ℝ} (hW : WaveData I.labelled Λ K₀ ε M η) (H : AlignedPhases I) {C : ℝ}
    (ht : F.signedFaces.RestrictedBounds (I.uniform F.normal.comparison).length Subset.rfl C)
    {σ : Sign} {N : ℝ≥0} (hN : ErrorBounds I σ N) :
    let hc := F.normal.comparison
    let K := Time.Domain.closedInterval (I.uniform hc).length
    let B := (I.uniform hc).cutting (I.uniform hc).length Subset.rfl
    letI := B.charts
    letI := B.manifold
    letI := TimeCut.leafCharts (t := cutClock (I.uniform hc).times) (K := K)
      (J := (I.uniform hc).times) Subset.rfl
    letI := TimeCut.leafManifold (t := cutClock (I.uniform hc).times) (K := K)
      (J := (I.uniform hc).times) Subset.rfl
    BandInputs ((I.uniform hc).framed_slab (I.uniform hc).length Subset.rfl) I.labelled
      (cutLabels (I.uniform hc) I.labelled.toFramed) σ ((input_labels I hc).phase hW σ)
      (forwardConstant P) N C.toNNReal C.toNNReal := by
  intro hc K B
  letI := B.charts
  letI := B.manifold
  letI := TimeCut.leafCharts (t := cutClock (I.uniform hc).times) (K := K)
    (J := (I.uniform hc).times) Subset.rfl
  letI := TimeCut.leafManifold (t := cutClock (I.uniform hc).times) (K := K)
    (J := (I.uniform hc).times) Subset.rfl
  have L := input_labels I hc
  have hb := label_inputs hW σ (cap_matrix I) (fun _ hf => cap_class I he σ hf) L
  have h₁ := (ht σ).1
  exact {
    first := hb.1
    second := hb.2
    initial := wave_initial I he hW σ
    dispersion := ⟨1/800,1/2400,by norm_num,le_rfl,by norm_num,by norm_num,
      input_dispersion hc H σ (L.phase hW σ)⟩
    trace := h₁.1
    fourth := h₁.2.2
    source := fun f hf => (L.source_norm hW hf).trans_le (hN.source f hf)
    source_differential := fun f hf =>
      (L.source_differential hW hf).trans_le (hN.differential f hf) }

end Curvature.Strategy.PrefixWaves
