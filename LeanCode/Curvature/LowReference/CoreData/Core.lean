import Curvature.LowReference.CoreData.Residual
import Curvature.LowReference.Prefix.Faces
import Curvature.LowReference.Prefix.Prefix
import Curvature.Strategy.PrefixWaves.Slices

/-!
# The core data of a prepared prefix

Lemma `st:fd180-2:core`, first conclusion. The cap size of a wave record is at most the threshold
`ε_sel` of the selected inverse of the preparation. Hence the selected map of the physical metric
`g_J(4x) = g(0)` and of the phases `(-U(·,-ω),U)` at time zero is available, with the constant
`C_sel`. An error record for the product, the phases and `(K_R,η)` bounds the residual of the
half-waves on the core by `α = √2 K_R η`. This gives the core data over the wave data of the record,
at comparison two, `K = K_W` and graph weight `η_*`, with `C_U = 3·10⁶K_W²` and
`C_I' ≤ max(1,C_sel/(2π)^{3/2})`. There is no smallness condition on `K_R η`.
-/

open Filter MeasureTheory Module Set TopologicalSpace Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.CapCore

open Aggregation.AssembledError (ErrorRecord PhaseProduct)
open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open Initial.CauchyRows (Rows)
open Initial.Inversion (Data)
open Initial.SelectedInverse (Realization)
open NormalRecord (Low Multipliers Prefix PrefixChoices Record WaveChoices WaveRecord)
open Optical.NormalData (Sign minus plus)
open Optical.NormalizedPhase.Interval
open ProductSlab (CapGraph CoreData cauchyConstant chartConstant chartWeight)
open RicciCoordinates (field)
open Strichartz.CapTrace (capPhase)
open Strichartz.FixedFace (initial jointPhase)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

variable {c : Extension.Classical.Choices} {A₀ : Extension.Classical.Setup c}
  {p : Parameters A₀}

section Record

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The product and the phases of a normal record as the product of the error record. -/
def recordProduct : PhaseProduct N.S :=
  phaseProduct N.datum.geometry fun _ ht => (N.lapse ht).1

/-- The slab and the phases are those of the record. -/
theorem recordProduct_fields : (recordProduct N).slab = N.datum.framed.product ∧
    (recordProduct N).u = N.phases.u := ⟨rfl,rfl⟩

variable {N}

/-- The selected inverse for the input of the record, when the cap size is at most `θ_cap`. The
metric is the physical one and the seed of the data has the phases `-U(x,-ω)` and `U(x,ω)`. -/
theorem record_inverse {w : WaveChoices L} (h : N.capSize ≤ w.θ) :
    ∃ (d : Data N.datum.input.h N.datum.input.g (Initial.Inversion.p N.datum.U minus) (3/2))
      (r : Rows d 4), Realization d r := by
  have hs : N.datum.input.d.η.toReal ≤ L.choices.inverse.ε :=
    (N.capSize_le.2.2.2 N.datum.s).trans_le (h.trans (w.cap_le.trans (min_le_left _ _)))
  exact (L.choices.inverse.inverse N.datum.input hs).inverse

variable (N)

/-- The metric of the labelled product at time zero is the physical metric of the input. -/
theorem record_metric : N.datum.geometry.labelled.form N.datum.geometry.labelled.full
    (initial N.datum.geometry.labelled.toFramed) = field N.datum.input.h := by
  funext x
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  refine (Strategy.PrefixWaves.labelled_form N.datum.geometry _ x v w).trans ?_
  exact DFunLike.congr_fun (DFunLike.congr_fun (N.datum.cap_fields x).1 v) w

/-- The phases at time zero are the two phases of the seed. -/
theorem record_phases (σ : Sign) : capPhase (jointPhase N.datum.geometry.labelled σ)
    (slice (initial N.datum.geometry.labelled.toFramed)) =
      Initial.Inversion.p (Initial.Inversion.p N.datum.U minus) σ := by
  obtain ⟨h₁,h₂⟩ := Initial.SelectedInverse.signs N.datum.U
  obtain ⟨x,rfl | rfl⟩ := σ
  · refine Eq.trans (funext fun z => ?_) h₂.symm
    exact (WaveRecord.cap_values N z.1 z.2).2
  · refine Eq.trans (funext fun z => ?_) h₁.symm
    exact (WaveRecord.cap_values N z.1 z.2).1

variable {N}

/-- The core data over the wave data of a wave record, from an error record for its product and
its phases. -/
theorem record_core {w : WaveChoices L} (H : WaveRecord w N) {K_R : ℝ}
    (E : ErrorRecord (recordProduct N) K_R N.q.η) :
    ∃ (X : CapGraph (N.datum.geometry.labelled.leaf 0) (chartWeight w.η))
      (_ : CompleteSpace X.Pairs) (_ : SeparableSpace X.Pairs) (P : CoreData H.wave X.Pairs),
      (∀ k, P.spectral k = pairClass (X.pair k)) ∧ (∀ k, P.A₀ k = X.map k) ∧
        P.α = √2 * K_R * N.q.η ∧
          P.C_I ≤ max 1 (L.choices.inverse.C / (2 * Real.pi) ^ (3/2:ℝ)) := by
  obtain ⟨d,r,hr⟩ := record_inverse H.cap
  have hα : 0 ≤ √2 * K_R * N.q.η :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans E.one_le)) E.pos.le
  have hres : ResidualBound N.datum.geometry.labelled (√2 * K_R * N.q.η) := by
    rw [mul_assoc]
    exact residual_bound E
  exact exists_core H.wave hr d.physical (record_metric N) (record_phases N) hα hres

end Record

section Prefix

variable {Q : PrefixChoices p} {M d ε : ℝ}

/-- **Lemma** `st:fd180-2:core`, first conclusion. A prefix with an error record for the same
product, phases and `(K_R,η)` has the core data of `st:fm161-3:cap-data` at comparison two,
`K = K_W` and weight `η_*`. The space is the space `X_*` of `st:fb179-1:cap-graph` with its cap
map. The constants are `α = √2 K_R η`, `C_f = 10⁶K_W²`, `C_U = 3·10⁶K_W²` and
`C_I' ≤ max(1,C_sel/(2π)^{3/2})`. -/
theorem prefix_core (N : Prefix.{u} Q M d ε) {K_R : ℝ}
    (E : ErrorRecord (recordProduct N.record) K_R N.record.q.η) :
    (chartWeight Q.wave.η : ℝ) = Q.wave.η ∧
      chartConstant Q.wave.K = 10 ^ 6 * Q.wave.K ^ 2 ∧
      cauchyConstant Q.wave.K = 3 * 10 ^ 6 * Q.wave.K ^ 2 ∧
    ∃ (X : CapGraph (N.record.datum.geometry.labelled.leaf 0) (chartWeight Q.wave.η))
      (_ : CompleteSpace X.Pairs) (_ : SeparableSpace X.Pairs)
      (P : CoreData N.optical.wave X.Pairs),
      (∀ k, P.spectral k = pairClass (X.pair k)) ∧ (∀ k, P.A₀ k = X.map k) ∧
        P.α = √2 * K_R * N.record.q.η ∧
          P.C_I ≤ max 1 (Q.low.choices.inverse.C / (2 * Real.pi) ^ (3/2:ℝ)) := by
  refine ⟨N.optical.chart.1,N.optical.chart.2.1,?_,record_core N.optical E⟩
  rw [cauchyConstant,N.optical.chart.2.1]
  ring

end Prefix

end Curvature.LowReference.CapCore
