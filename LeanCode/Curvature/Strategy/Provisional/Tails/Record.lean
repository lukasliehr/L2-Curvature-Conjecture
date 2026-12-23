import Curvature.Strategy.Provisional.Ordinary.Qualitative
import Curvature.Strategy.Provisional.Tails

/-!
# The qualitative record of an exterior datum

The charts of `st:a28-optical-prefix:tails` in the positive projection bases form a qualitative
record of `st:fd152-4:paths`: the bounds of the differentials compare the labels, the curvature
paths are those of the graph charts, and the maxima are finite. This is the form in which
`st:fd152-4:prefix-inputs` uses the lemma.
-/

open Set Manifold
open scoped ENNReal Manifold
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (AngularBasis)

variable {S Λ K : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

/-- Charts with the conclusions of the lemma in positive graph bases form a qualitative record. -/
def TailCharts.record {L : LabelCharts h} (H : TailCharts L o K) (hK : 1 ≤ K)
    (hp : ∀ σ θ, (L.graphChart σ θ).Positive o) : QualitativeRecord h o where
  toLabelCharts := L
  positive := hp
  comparison := ⟨Λ*K^2,LabelCharts.Bounded.comparison (L := { L with positive := hp })
    (H.differentials.bounded hK)⟩
  paths := H.paths
  graph_finite σ θ c := (H.maxima σ θ c).1.trans_lt ENNReal.ofReal_lt_top
  angular_finite σ θ c := (H.maxima σ θ c).2.trans_lt ENNReal.ofReal_lt_top

/-- Charts in all bases give a record in some positive graph bases and in given round bases. -/
theorem exists_record (hK : 1 ≤ K)
    (H : ∀ plane round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ, ∃ L : LabelCharts h,
      L.plane = plane ∧ L.round = round ∧ TailCharts L o K)
    (round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ) :
    ∃ R : QualitativeRecord h o, R.round = round ∧ TailCharts R.toLabelCharts o K := by
  have hp (σ : Sign) (θ : Sphere) : ∃ a : AngularBasis θ, ∀ C : FaceChart T σ θ,
      (∀ x, C.inverse (0,x) = graphLabels T σ a x) → C.Positive o := by
    refine exists_positive_basis h o σ θ fun a => ?_
    let plane (σ' : Sign) (θ' : Sphere) : AngularBasis θ' := open Classical in
      if h : θ = θ' then h ▸ a else PhaseSlab.planeBasis θ'
    obtain ⟨L,hL,-,hc⟩ := H plane round
    refine ⟨L.graph σ θ 0,fun x => ((hc.caps σ θ x).1).trans ?_⟩
    rw [hL]
    exact congrArg (fun b => graphLabels T σ b x) (dif_pos rfl)
  choose plane hplane using hp
  obtain ⟨L,hL,hr,hc⟩ := H plane round
  exact ⟨hc.record hK fun σ θ => hplane σ θ _ fun x => hL ▸ (hc.caps σ θ x).1,hr,hc⟩

end Curvature.Strategy.Provisional
