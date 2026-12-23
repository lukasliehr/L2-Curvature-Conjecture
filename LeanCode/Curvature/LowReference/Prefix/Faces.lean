import Curvature.LowReference.Prefix.WaveRecord
import Curvature.Optical.SignedFaces.Hessian
import Curvature.Strichartz.FixedFace.Chart

/-!
# Faces and charts of the wave record

For `st:fd180-1:wave-record`. The phases of a wave record are signed faces of the product with the
comparison two, and fixed signed phase data for both signs. The stored bounds of the frame Hessian
give the hypotheses (Ht) and (H4) of `st:strichartz-energy-bridge:inputs` with the numbers `C_H` and
`C₄` on every restriction of positive length. On a singleton the section bound remains and the face
norm vanishes. The wave data give the common chart with the constant `10⁶K_W²` and its restrictions,
and the caps carry the phases `(-U(x,-ω),U(x,ω))` in the order `(+,-)`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal NNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord.WaveRecord

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Initial.Annulus (Parameters)
open Optical (SignedFaces)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Strategy.Provisional (PhasePair)
open Strichartz (frameH)
open TimeCut (Cut)

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] Optical.ReferenceCut.leafCharts Optical.ReferenceCut.leafManifold

local notation "A₀" => Optical.NormalizedPhase.Interval.model

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {w : WaveChoices L} {μ : Multipliers L} {ε : ℝ} {N : Record.{u} μ ε}

/-- The null lapse and the normal of the family `v_σ` are `b_σ` and `σN_σ`. -/
theorem family_fields (N : Record.{u} μ ε) (σ : Sign) (q : N.datum.framed.times × Space)
    (θ : Sphere) : (N.family σ).b q θ = (N.phases.strichartz σ).b q θ ∧
      (N.family σ).N q θ = σ.val • (N.phases.strichartz σ).N q θ :=
  let h := (N.phases.strichartz σ).family_fields (PhasePair.time_slab N.datum.framed) q θ
  ⟨h.1,h.2.1⟩

/-- The phase `σu_σ` has the null lapse and the normal of the family `v_σ`. -/
theorem smul_fields (N : Record.{u} μ ε) (σ : Sign) (q : N.datum.framed.times × Space) :
    ((N.phases.strichartz σ).smul σ.property).b q = (N.family σ).b q ∧
      ((N.phases.strichartz σ).smul σ.property).N q = (N.family σ).N q :=
  ⟨((N.phases.strichartz σ).smul_b σ.property q).trans
      (funext fun θ => (family_fields N σ q θ).1.symm),
    funext fun θ => ((N.phases.strichartz σ).smul_N σ.property q θ).trans
      (family_fields N σ q θ).2.symm⟩

/-- The bounds of the null lapse and of the angular differentials with the comparison number two. -/
theorem comparison (H : WaveRecord w N) (σ : Sign) (q : N.datum.framed.times × Space)
    (θ : Sphere) : let U := (N.phases.strichartz σ).smul σ.property
    U.b q θ ∈ Icc (1/2 : ℝ) 2 ∧ ‖angularD (U.b q) θ‖ ≤ 2 ∧ ∀ ζ : planeAt θ,
      1/2 * ‖ζ‖^2 ≤ N.datum.framed.field q (angularD (F := Optical.NormalData.Event) (U.N q) θ ζ)
        (angularD (F := Optical.NormalData.Event) (U.N q) θ ζ) ∧
      N.datum.framed.field q (angularD (F := Optical.NormalData.Event) (U.N q) θ ζ)
        (angularD (F := Optical.NormalData.Event) (U.N q) θ ζ) ≤ 2 * ‖ζ‖^2 := by
  intro U
  obtain ⟨h₁,h₂⟩ := smul_fields N σ q
  have hb := (H.dispersive σ).phase q q.1.property θ
  change |(N.family σ).b q θ - 1| + ‖angularD ((N.family σ).b q) θ‖ ≤ 1/800 at hb
  have ha := abs_nonneg ((N.family σ).b q θ - 1)
  have hn := norm_nonneg (angularD ((N.family σ).b q) θ)
  have hc := abs_le.mp (show |(N.family σ).b q θ - 1| ≤ 1/800 by linarith)
  change ((N.phases.strichartz σ).smul σ.property).b q θ ∈ _ ∧
    ‖angularD (((N.phases.strichartz σ).smul σ.property).b q) θ‖ ≤ 2 ∧ _
  rw [h₁]
  refine ⟨⟨by linarith [hc.1],by linarith [hc.2]⟩,by linarith,fun ζ => ?_⟩
  have h := abs_le.mp ((H.dispersive σ).gram q q.1.property θ ζ ζ)
  rw [real_inner_self_eq_norm_sq] at h
  change -(1/800 * ‖ζ‖ * ‖ζ‖) ≤ N.datum.framed.field q
      (angularD (F := Optical.NormalData.Event) ((N.family σ).N q) θ ζ)
        (angularD (F := Optical.NormalData.Event) ((N.family σ).N q) θ ζ) - ‖ζ‖^2 ∧
    N.datum.framed.field q (angularD (F := Optical.NormalData.Event) ((N.family σ).N q) θ ζ)
      (angularD (F := Optical.NormalData.Event) ((N.family σ).N q) θ ζ) - ‖ζ‖^2 ≤
        1/800 * ‖ζ‖ * ‖ζ‖ at h
  rw [← h₂] at h
  constructor <;> nlinarith [h.1,h.2,sq_nonneg ‖ζ‖]

/-- The phases of the record as signed faces of the product with comparison two. -/
def signedFaces (H : WaveRecord w N) : SignedFaces N.uniform where
  u σ := N.phases.joint σ
  phase σ := N.phases.strichartz σ
  charts σ r θ := (H.dispersive σ).charts r r.property θ
  null_lapse σ q θ := (H.comparison σ q θ).1
  angular σ q θ := (H.comparison σ q θ).2.1
  gram σ q θ ζ := (H.comparison σ q θ).2.2 ζ

/-- For both signs the phase `u_σ` gives fixed signed phase data with the comparison number two. -/
theorem fixed (H : WaveRecord w N) (σ : Sign) : N.phases.Fixed σ 2 := H.signedFaces.fixed σ

/-- The sections and faces of `u_σ` are those of the signed faces. -/
theorem measures (H : WaveRecord w N) (σ : Sign) (θ : Sphere) (v : ℝ) :
    (∀ t ∈ Icc 0 N.S, (N.phases.signed σ θ).sectionArea t v =
      H.signedFaces.area σ θ (σ.val*v) t) ∧
    N.phases.face σ θ v = H.signedFaces.faceMeasure σ θ (σ.val*v) :=
  H.signedFaces.leaf_measures σ θ (N.phases.signed σ θ) v

/-- The hypotheses (Ht) and (H4) for the frame Hessian of `u_σ` on every restriction of positive
length, with the numbers `C_H` and `C₄` for both signs. -/
theorem restricted_traces (H : WaveRecord w N) {r s : ℝ} (hrs : r < s)
    (hK : (Time.Domain.closedInterval hrs).carrier ⊆ N.uniform.times.carrier) (σ : Sign) :
    let K := Time.Domain.closedInterval hrs
    let C := N.uniform.cutting hrs hK
    letI := C.charts
    letI := C.manifold
    letI := TimeCut.leafCharts (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times) hK
    letI := TimeCut.leafManifold (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times) hK
    let F := N.uniform.framed_slab hrs hK
    let U := H.signedFaces.restricted_phase σ hrs hK
    Strichartz.Inputs.hessianTrace F U ≤ w.CH ∧ Strichartz.Inputs.Ht F U ∧
      Strichartz.Inputs.H4 F U w.C₄ := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := TimeCut.leafCharts (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times) hK
  letI := TimeCut.leafManifold (t := cutClock N.uniform.times) (K := K) (J := N.uniform.times) hK
  intro F U
  let W := H.signedFaces
  have he (i k : Fin 3) (θ : Sphere) (q : ℝ≥0∞)
      (ν : Measure (Cut (cutClock N.uniform.times) K)) :
      eLpNorm (fun p => frameH F.setting (fun z => W.u σ (z.1.val,z.2)) i k (p,θ)) q ν =
        eLpNorm (fun p => frameH N.uniform.setting (W.u σ) i k (p,θ)) q (ν.map Subtype.val) := by
    rw [eLpNorm_map_measure (W.entry_continuous σ θ i k).aestronglyMeasurable
      measurable_subtype_coe.aemeasurable]
    exact congrArg (eLpNorm · q ν) (funext (W.restricted_entry σ θ hrs hK i k))
  have ht : Strichartz.Inputs.hessianTrace F U ≤ w.CH :=
    iSup_le fun i => iSup_le fun k => iSup_le fun τ => iSup_le fun θ => iSup_le fun v => by
      rw [he i k θ 2,(W.restricted_measures σ θ hrs hK v).1 τ,
        ← (H.measures σ θ v).1 τ (hK τ.property)]
      exact H.sections σ i k θ v τ (hK τ.property)
  refine ⟨ht,ht.trans_lt ENNReal.coe_lt_top,fun i k θ v => ?_⟩
  rw [he i k θ 4,(W.restricted_measures σ θ hrs hK v).2,← (H.measures σ θ v).2]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (H.faces σ i k θ v)

/-- On a singleton the section bound remains and the norms on the faces vanish. -/
theorem singleton_traces (H : WaveRecord w N) {t : ℝ} (ht : t ∈ Icc 0 N.S) (σ : Sign)
    (i k : Fin 3) (θ : Sphere) (v : ℝ) :
    eLpNorm (fun q => frameH N.uniform.setting (N.phases.joint σ) i k (q,θ)) 2
      ((N.phases.signed σ θ).sectionArea t v) ≤ w.CH ∧
    ∀ (f : N.datum.framed.times × Space → ℝ) (z : ℝ≥0∞),
      eLpNorm f z ((N.phases.face σ θ v).restrict {q | q.1.val ∈ Icc t t}) = 0 := by
  refine ⟨H.sections σ i k θ v t ht,fun f z => ?_⟩
  rw [(H.measures σ θ v).2]
  exact H.signedFaces.singleton_norm σ θ f z t

section Chart

open ProductSlab (CommonChart Face Window chartConstant chartWeight)

/-- The common chart of `st:fd149-1:common-chart` for the wave data of the record: the graph weight
is `η_*` and the constant is `10⁶K_W²`. The chart restricts to every window of positive length with
the same constants, and integrals over a singleton vanish. The joint representatives of the forcing
spaces and the source norm `‖dF‖_{L²(dV)}` are those of `CommonChart.forcing_norms`. -/
theorem chart (H : WaveRecord w N) : let D := N.datum.geometry.labelled
    (chartWeight w.η : ℝ) = w.η ∧ chartConstant w.K = 10 ^ 6 * w.K ^ 2 ∧
    CommonChart D D.full 2 w.K ε μ.M w.η ∧ (∀ V : Window N.S, CommonChart D V 2 w.K ε μ.M w.η) ∧
    ∀ (V : Window N.S) (t : ℝ) (f : V.J × Space → ℝ≥0∞),
      (∫⁻ q in {q | q.1.val = t}, f q ∂D.vol V) = 0 ∧
        ∀ G : Face D V, (∫⁻ q in {q | q.1.val = t}, f q ∂G.measure) = 0 := by
  intro D
  refine ⟨H.wave.chart_constants.1,H.wave.chart_constants.2.1.trans (by ring),H.wave.chart,
    fun V => (H.wave.chart.restrict (V := V) V.sub).1,fun V t f =>
      CommonChart.singleton_integrals t f⟩

end Chart

/-- The phases at time zero in the order `(+,-)` are `-U(x,-ω)` and `U(x,ω)`. -/
theorem cap_values (N : Record.{u} μ ε) (x : Space) (θ : Sphere) :
    let q : N.datum.framed.times × Space := (⟨0,le_rfl,N.length.1.le⟩,x)
    N.phases.joint Optical.NormalData.plus (q,θ) = -N.datum.U (x,-θ) ∧
      N.phases.joint Optical.NormalData.minus (q,θ) = N.datum.U (x,θ) :=
  ⟨(N.cap_phases x θ).2.1,(N.cap_phases x θ).1⟩

end Curvature.NormalRecord.WaveRecord
