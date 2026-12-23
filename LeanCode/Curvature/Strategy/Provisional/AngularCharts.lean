import Curvature.Strategy.Provisional.AngularCharts.Record
import Curvature.Strategy.Provisional.AngularData
import Curvature.Strategy.Provisional.CapCharts

/-!
# Angular charts on a capped prefix

Lemma `st:fd152-2:angular-charts`. The cap bounds of the prepared seed and a bound `r ≤ 1/1000` for
the four norms of `χ, d, κ̄, ζ` on the rays of the plus branch are the hypotheses of the
quantitative ray theorem on the closed prefix. Its conclusions hold for both signed phases, with
constants independent of the input. They contain the angular record with the seed constant two.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.NormalData (Event Seed Sign plus minus Ψ)
open Optical.NormalizedPhase (Conclusions roundLabel)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The estimates of `st:fd152-2:angular-charts` at the size `r` in the fields of a transported
datum with the seed `a`. The labels are `A_t = (v_σ,d_ωv_σ)(t,·,ω)` with values in `ℝ × T*_ω𝕊²`, and
`e_ω` is the product of the real and dual round metrics. The dispersive hypotheses (D1) to (D5)
refer to the phase families of `v_σ` on the normal product, and `full` contains all conclusions of
the quantitative ray theorem on `[0,S]`. -/
structure AngularEstimates {S Λ : ℝ} {T : TransportedDatum S} (h : UniformDatum T Λ) (a : Seed)
    (r : ℝ) : Prop where
  metric : ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ,
    ⇑e = Ψ (fun q => T.v σ (q.1,q.2.1) q.2.2) t θ ∧
    ∀ y Y Z, |T.slab.slice (t,e.symm y) (fderiv ℝ e.symm y Y) (fderiv ℝ e.symm y Z) -
      roundLabel Y Z| ≤ 128 * r * ‖Y‖ * ‖Z‖
  pointwise : ∀ (σ : Sign) (q : Event), q.1 ∈ Icc 0 S → ∀ θ, |T.b σ q θ - 1| +
    ‖angularD (T.b σ q) θ‖ + ‖angularGram T σ q θ - innerSL ℝ‖ ≤ 128 * r
  dispersive : 128 * r ≤ 1/800 → ∀ σ : Sign, ∀ K ⊆ Icc 0 S, K.OrdConnected →
    (h.normalized_phase σ).family.Hypotheses K (1/800)
  full : Conclusions h.product a r T.u

theorem AngularEstimates.of_conclusions {S Λ r : ℝ} {T : TransportedDatum S}
    {h : UniformDatum T Λ} {a : Seed} (H : Conclusions h.product a r T.u) :
    AngularEstimates h a r where
  metric σ θ _ ht := h.label_metric (H.charts σ) θ ht
  pointwise σ _ hq θ := h.label_pointwise (H.charts σ) hq θ
  dispersive hr σ K hK hI := (H.charts σ).dispersive hr K hK hI
  full := H

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Witnesses `ε_A,C_A'` of `st:fd152-1:cap-angular` at a preparation. -/
structure AngularWitness (P : Preparation p) (εA CA : ℝ) : Prop where
  range : εA ∈ Ioc 0 P.threshold
  pos : 0 < CA
  bound : ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold), D.d.η.toReal ≤ εA →
    ∀ σ : Sign, AngularCap D.h (capPhase (P.U D hs) σ) (CA * D.d.η.toReal)

theorem exists_angularWitness (P : Preparation p) : ∃ εA CA : ℝ, AngularWitness P εA CA := by
  obtain ⟨εA,CA,h₁,h₂,h₃⟩ := cap_angular P
  exact ⟨εA,CA,h₁,h₂,h₃⟩

section Cap
variable {S : ℝ} {P : Preparation p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {T : TransportedDatum S}

/-- A cap bound for the prepared seed in the fields of the transported datum. -/
theorem CapValues.angular (hT : CapValues P D hs T) {σ : Sign} {M : ℝ}
    (h : AngularCap D.h (capPhase (P.U D hs) σ) M) (θ : Sphere) (x : Space) :
    |Real.log (T.b σ (0,x) θ)| + ‖angularD (fun ν => Real.log (T.b σ (0,x) ν)) θ‖ +
      ‖angularGram T σ (0,x) θ - innerSL ℝ‖ ≤ M := by
  refine transported_angular T σ θ x ?_
  have hu : capSeed T σ = capPhase (P.U D hs) σ := funext fun q => hT.v σ q.1 q.2
  rw [hu,(hT.matrices σ).1]
  exact h

/-- The plus phase at time zero is the signed cap seed `a_+(x,ω) = -U(x,-ω)`. -/
theorem CapValues.seed (hT : CapValues P D hs T) :
    (fun q : Space × Sphere => T.u plus (0,q.1,q.2)) = signedSeed (P.U D hs) plus := by
  rw [signedSeed_plus]
  exact funext fun q => hT.outgoing q.1 q.2

/-- The two phases are reflections of each other at time zero. -/
theorem CapValues.reflection (hT : CapValues P D hs T) (x : Space) (θ : Sphere) :
    T.u minus (0,x,θ) = -T.u plus (0,x,-θ) := by
  rw [hT.incoming,hT.outgoing,neg_neg,neg_neg]

end Cap

variable {S d d₀ : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

/-- The conclusions of the ray theorem contain the angular record with the seed constant two. -/
theorem AngularRecord.of_conclusions {I : Inputs P D hs S d z} {Λ r K : ℝ}
    (h : UniformDatum I.transported Λ) (H : Conclusions h.product I.plusSeed r I.transported.u)
    (hr : 128 * r ≤ 1/2)
    (hK : Initial.PhysicalSeed.PhaseFields (signedSeed (P.U D hs) plus) K) :
    AngularRecord I 2 := by
  have ha : I.plusSeed = signedSeed (P.U D hs) plus := I.capValues.seed
  rw [← ha] at hK
  refine .of_comparison one_le_two (fun q hq θ => ?_)
    (fun σ θ a => h.exists_angularChart (H.charts σ) hr a)
    (fun σ => h.angular_comparison (H.charts σ) hr) hK.gradient ⟨K,hK.hessian⟩ hK.charts
  have he := H.antipodal q.1 hq q.2 (-θ)
  rw [neg_neg] at he
  change (1:ℝ) * I.transported.u plus (q.1,q.2,θ) = (-1:ℝ) * I.transported.u minus (q.1,q.2,-θ)
  rw [← he,one_mul,neg_one_mul]

/-- **Lemma** `st:fd152-2:angular-charts`. Fix the common choices and witnesses `ε_A,C_A'` of the
cap bounds, and put `C_cap = max(1,C_A')`. There are `a₁ > 0` and `A_seed ≥ 1`, depending on the
choices alone, such that for all prefix inputs with the normal record and `ε_in ≤ a₁`, a bound
`C_cap ε_in ≤ r ≤ 1/1000` for the sum of the four `L²(dt)` norms of `χ, d, κ̄, ζ` on every ray of
the plus branch gives the angular record with `A_seed`, the estimates in the angular labels, the
conditional dispersive hypotheses and all conclusions of the quantitative ray theorem at `r`. The
cap bound holds on the plus branch with `C_cap ε_in`, for the prepared seed and for the phase `v_+`
at time zero. -/
theorem angular_charts (P : Choices p) {εA CA : ℝ} (hA : AngularWitness P.toPreparation εA CA) :
    ∃ a₁ Aseed : ℝ, a₁ ∈ Ioc 0 P.threshold ∧ 1 ≤ Aseed ∧
      ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) {S d d₀ : ℝ} {z : Sizes}
        (I : Inputs P D hs S d z) (N : NormalRecord I d₀) {r : ℝ}, D.d.η.toReal ≤ a₁ →
        (∀ (θ : Sphere) (v : ℝ) (γ : ℝ → Space), IsRay I.transported plus θ v γ →
          raySum I.transported plus θ S γ ≤ ENNReal.ofReal r) →
        max 1 CA * D.d.η.toReal ≤ r → r ≤ 1/1000 →
          AngularRecord I Aseed ∧
          AngularEstimates (I.uniformDatum N.comparison) I.plusSeed r ∧
          AngularCap D.h (capPhase (P.U D hs) plus) (max 1 CA * D.d.η.toReal) ∧
          ∀ (θ : Sphere) (x : Space), |Real.log (I.transported.b plus (0,x) θ)| +
            ‖angularD (fun ν => Real.log (I.transported.b plus (0,x) ν)) θ‖ +
              ‖angularGram I.transported plus (0,x) θ - innerSL ℝ‖ ≤
                max 1 CA * D.d.η.toReal := by
  obtain ⟨aS,ha,HS⟩ := cap_charts P.toPreparation
  refine ⟨min εA aS,2,⟨lt_min hA.range.1 ha.1,(min_le_right _ _).trans ha.2⟩,one_le_two,?_⟩
  intro D hs S d d₀ z I N r he hR hr₀ hr
  have hε : 0 ≤ D.d.η.toReal := ENNReal.toReal_nonneg
  have hC : AngularCap D.h (capPhase (P.U D hs) plus) (max 1 CA * D.d.η.toReal) := by
    have hb := hA.bound D hs (he.trans (min_le_left _ _)) plus
    exact ⟨hb.nonzero,fun θ x => (hb.bound θ x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)⟩
  have hcap := I.capValues.angular hC
  obtain ⟨K,hK⟩ := HS D hs (he.trans (min_le_right _ _))
  have hp := hK plus
  have hs' : (fun q : Space × Sphere => I.transported.u plus (0,q.1,q.2)) =
      signedSeed (P.U D hs) plus := I.capValues.seed
  have h₀ : 0 ≤ r := (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hε).trans hr₀
  have H : Conclusions (I.uniformDatum N.comparison).product I.plusSeed r I.transported.u :=
    (I.uniformDatum N.comparison).ray_conclusions (A₀ := 2) (hs' ▸ hp.smooth) (hs' ▸ hp.charts)
      I.capValues.reflection hcap hr₀ hR ⟨h₀,hr⟩
  exact ⟨.of_conclusions _ H (by linarith) hp,.of_conclusions H,hC,hcap⟩

end Curvature.Strategy.Provisional
