import Curvature.Dispersive.TwoPoint.Basic
import Curvature.NormalRecord.Fields
import Curvature.Strategy.Framed.Uniform
import Curvature.Strategy.Provisional.JointPhase
import Curvature.Strichartz.FixedFace.Data

/-!
# The optical and wave fields of a normal record

Definition `st:fd180-1:wave-record`. The numbers `K_W ≥ 1`, `η_* > 0`, `C_H, C₄ ≥ 0` and the cap
threshold `θ_cap > 0` belong to the low choices, before the size multipliers and the datum. On the
product of the record a wave record contains the size tests, the two optical charts with the
comparison two, `|b_σ - 1| ≤ 1/128`, the hypotheses (D1)–(D5) at `1/800` and the alignment at
`1/2400` for `v_σ = σu_σ`, the bounds of the frame Hessian of `u_σ` on all sections and faces, and
the fixed-face wave data at comparison two with the coefficient bound `K_W m`, the scalar constant β
and the graph weight `η_*`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal NNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Angular (Space Sphere)
open Dispersive (Aligned Target)
open Initial.Annulus (Parameters)
open Optical (opticalMap)
open Optical.Lapse (UniformProduct)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Strategy.Provisional (PhasePair)
open Strichartz (frameH)
open Strichartz.FixedFace (WaveData)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A₀" => Optical.NormalizedPhase.Interval.model

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The constants of the optical and wave fields. They are chosen with the low choices. The pair
`(C_sel,ε_sel)` is the inverse witness of the preparation, and `ε_g` is its graph threshold. -/
structure WaveChoices (L : Low p) where
  K : ℝ
  η : ℝ
  CH : ℝ≥0
  C₄ : ℝ≥0
  θ : ℝ
  one_le : 1 ≤ K
  weight_pos : 0 < η
  weight_le : η ≤ (40 * K * (10 ^ 4 * K ^ 2))⁻¹
  cap_pos : 0 < θ
  cap_le : θ ≤ min L.choices.inverse.ε L.choices.threshold

namespace Record

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The phases `u_σ` of the record in the original labels. -/
def phases : PhasePair N.datum.framed := N.datum.geometry.phases

/-- The product of the record with the comparison `I/2 ≤ g_t ≤ 2I` and the lapse in `[1/2,1]`. -/
def uniform : UniformProduct N.S 2 where
  toFramed := N.datum.framed
  time := N.length.2
  one := one_le_two
  lapse z hz := (N.lapse hz.1).1 z.2
  comparison z hz v := by
    have h := N.metric_two hz.1 z.2 v
    rwa [one_div] at h
  limit t ht := (N.lapse ht).2
  vacuum := N.datum.geometry.vacuum
  maximal := N.datum.geometry.maximal

/-- The phase family `v_σ = σu_σ` on the closed product. -/
theorem family (σ : Sign) : Dispersive.PhaseFamily (V := Space) A₀ N.datum.framed.field
    N.datum.framed.times (cutClock N.datum.framed.times) (fun _ => Space) slice
    N.datum.framed.slabMetric.temporal.orientation (fun w => σ.val * N.phases.joint σ w) :=
  (N.phases.strichartz σ).family (PhasePair.time_slab N.datum.framed)

end Record

/-- **Definition** `st:fd180-1:wave-record`. -/
structure WaveRecord {L : Low p} (w : WaveChoices L) {μ : Multipliers L} {ε : ℝ}
    (N : Record.{u} μ ε) : Prop where
  size : N.q.η ≤ 1/64
  cap : N.capSize ≤ w.θ
  weight : max (w.K * N.q.m) N.q.β ≤ w.η
  charts : ∀ (σ : Sign) (t : N.datum.framed.times) (θ : Sphere),
    ∃ e : Space ≃ₘ^∞⟮𝓘(ℝ,Space),𝓘(ℝ,Target θ)⟯ Target θ,
      ⇑e = opticalMap (P := fun _ => Space) slice (N.phases.joint σ) t θ ∧
      ∀ y Y : Target θ,
        2⁻¹ * ‖Y‖ ^ 2 ≤ N.datum.framed.g (t.val,e.symm y) (fderiv ℝ e.symm y Y)
          (fderiv ℝ e.symm y Y) ∧
        N.datum.framed.g (t.val,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Y) ≤
          2 * ‖Y‖ ^ 2
  null_lapse : ∀ (σ : Sign) (q : N.datum.framed.times × Space) (θ : Sphere),
    |(N.phases.strichartz σ).b q θ - 1| ≤ 1/128
  dispersive : ∀ σ : Sign, (N.family σ).Hypotheses (Icc 0 N.S) (1/800)
  aligned : ∀ σ : Sign, Aligned (N.family σ) (Icc 0 N.S) (1/2400)
  sections : ∀ (σ : Sign) (i k : Fin 3) (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 N.S,
    eLpNorm (fun q => frameH N.uniform.setting (N.phases.joint σ) i k (q,θ)) 2
      ((N.phases.signed σ θ).sectionArea t v) ≤ w.CH
  faces : ∀ (σ : Sign) (i k : Fin 3) (θ : Sphere) (v : ℝ),
    eLpNorm (fun q => frameH N.uniform.setting (N.phases.joint σ) i k (q,θ)) 4
      (N.phases.face σ θ v) ≤ w.C₄
  wave : WaveData N.datum.geometry.labelled 2 w.K ε μ.M w.η

end Curvature.NormalRecord
