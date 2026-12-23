import Curvature.LowReference.CoreData.Core
import Curvature.LowReference.CoreData.CutAlignment
import Curvature.ProductSlab.Completed.CapTrace.Labels
import Curvature.ProductSlab.Completed.CapTrace.Selected
import Curvature.Strichartz.FixedFace.Bands

/-!
# The inputs of the band estimates on a wave record

For the second conclusion of `st:fd180-2:core`. On the full cut of the product of a wave record both
phases satisfy the conditions of `st:a20-fixed-bands:estimates`. The two cap bounds hold at
`C_in = (2π)^{3/2}C_sel`, the frame Hessian has the numbers `C_H` and `C₄` of the record, the phases
`v_σ` satisfy (D1)–(D5) at `1/800` and are aligned at `1/2400`, and an error record at `(K_R,η)`
with `K_R η ≤ 1` bounds both sources with the parameters `(1,1)`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal NNReal Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.LowReference.CapBands

open Aggregation.AssembledError (ErrorRecord)
open CapCore (recordProduct record_inverse record_metric record_phases residual_first
  residual_second)
open Initial.Annulus (Parameters)
open NormalRecord (Low Multipliers Record WaveChoices WaveRecord)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Restart.Completed (Energy)
open Strichartz (Annular)
open Strichartz.CapTrace (CapBounded capConstant capPhase initial_class label_inputs
  realization_bound)
open Strichartz.FixedFace (BandInputs InitialClass cutLabels initial jointPhase)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] Optical.ReferenceCut.leafCharts Optical.ReferenceCut.leafManifold

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The forward constant `C_in = (2π)^{3/2}C_sel` of the two cap bounds. -/
def capCost (L : Low p) : ℝ≥0 := capConstant (Real.toNNReal L.choices.inverse.C)

theorem capCost_coe (L : Low p) :
    ((capCost L : ℝ≥0) : ℝ) = (2 * Real.pi) ^ (3/2:ℝ) * L.choices.inverse.C := by
  rw [capCost,Strichartz.CapTrace.capConstant_coe,
    Real.coe_toNNReal _ (zero_le_one.trans L.choices.inverse.one_le)]

variable {L : Low p} {w : WaveChoices L} {μ : Multipliers L} {ε : ℝ} {N : Record.{u} μ ε}

/-- The selected cap map bounds the pair of every annular class for either sign. -/
theorem record_cap (H : WaveRecord w N) (σ : Sign) {f : Angular.Space → ℂ} (hf : Annular f) :
    ∃ y : Energy, CapBounded N.datum.input.h σ.val
      (capPhase (jointPhase N.datum.geometry.labelled σ)
        (slice (initial N.datum.geometry.labelled.toFramed))) f
      (Real.toNNReal L.choices.inverse.C) y := by
  obtain ⟨d,r,hr⟩ := record_inverse H.cap
  rw [record_phases N σ]
  exact realization_bound hf hr σ

/-- The conditions of the band theorem on the full cut, for either sign. -/
theorem cut_inputs (H : WaveRecord w N) {K_R : ℝ}
    (E : ErrorRecord (recordProduct N) K_R N.q.η) (hη : K_R * N.q.η ≤ 1) (σ : Sign) :
    let K := Time.Domain.closedInterval N.uniform.length
    let C := N.uniform.cutting N.uniform.length Subset.rfl
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times)
      Subset.rfl
    letI := TimeCut.leafManifold (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times)
      Subset.rfl
    BandInputs (N.uniform.framed_slab N.uniform.length Subset.rfl) N.datum.geometry.labelled
      (cutLabels N.uniform N.datum.geometry.labelled.toFramed) σ
      ((record_labels N).phase H.wave σ) (capCost L) 1 w.CH w.C₄ := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times)
    Subset.rfl
  letI := TimeCut.leafManifold (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times)
    Subset.rfl
  have hb := label_inputs H.wave σ (record_metric N) (fun _ hf => record_cap H σ hf)
    (record_labels N)
  have ht := H.restricted_traces N.uniform.length Subset.rfl σ
  have h₁ : ENNReal.ofReal (K_R * N.q.η) ≤ ((1:ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.ofReal_le_ofReal hη).trans_eq ENNReal.ofReal_one
  exact {
    first := hb.1
    second := hb.2
    initial := initial_class H.wave σ (record_metric N) fun _ hf => record_cap H σ hf
    dispersion := ⟨1/800,1/2400,by norm_num,le_rfl,by norm_num,by norm_num,
      cut_dispersion H σ ((record_labels N).phase H.wave σ)⟩
    trace := ht.1
    fourth := ht.2.2
    source := fun _ hf => ((record_labels N).source_norm H.wave hf).trans_le
      ((residual_first E σ hf).trans (mul_le_mul_left h₁ _))
    source_differential := fun _ hf => ((record_labels N).source_differential H.wave hf).trans_le
      ((le_add_self.trans (residual_second E σ hf)).trans (mul_le_mul_left h₁ _)) }

end Curvature.LowReference.CapBands
