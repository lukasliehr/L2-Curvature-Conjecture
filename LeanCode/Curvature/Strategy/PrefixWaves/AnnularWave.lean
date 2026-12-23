import Curvature.Strategy.FaceRecords.Basic
import Curvature.Strategy.PrefixInputs.Inputs
import Curvature.Strategy.PrefixWaves.CapSpaces
import Curvature.Strategy.PrefixWaves.Data
import Curvature.Strategy.PrefixWaves.TracePairs
import Curvature.Strategy.PrefixWaves.WaveCuts
import Curvature.Strategy.Selected.Scalar
import Curvature.Strategy.WaveSource.Source

/-!
# Wave data and the first annular evolution

Lemma `depth:annular-wave`. The witness `K_W ≥ 1` of `st:fd152-2:wave-norms` is chosen from the
preparation, the distortion bound and the lapse constant. For a selected datum on `[0,S]` whose
fields and phases have the provisional inputs and the face records at these two constants, and with
`max(η,β) ≤ η_*/K_W`, `η_* = (40K_W·10⁴K_W²)⁻¹`, the full product with the comparison
`Q = 2e^{2d_*}` carries the fixed-face data with `K = K_W`. Every closed cut of positive length has
the conclusions of `st:fd152-4:wave-cuts`, and the two descriptions of the cap norms agree at every
single time with the comparison factors of `[0,S]`. A square integrable majorant of `b⁻¹|τ|` gives
`□S_σf ∈ L²(dV)`, and if the traces of `S_σf` have the norms of `E₀ ∩ E_*`, the first completed
evolution with this pair and source is `S_σf`, with the first energy bound at `C = 10⁶K_W²`.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.PrefixWaves

open Angular (Space)
open Angular.Frequency (Sign)
open CapSpaces (LeafMetric energyPair firstSize firstSpace graphPair graphSize graphSpace leafMetric
  slopeSup_eq)
open Chart (Form)
open Initial.Annulus (Parameters)
open NormalGraph (prefixConstant)
open ProductSlab (CommonChart Window chartWeight η₀_le_one)
open Provisional
open Restart.Completed (Energy Graph Inter LeafMetrics metricSlope sizeOne sizeTwo sizeZ)
open Strichartz (partialD wave)
open Strichartz.FixedFace (WaveData initial jointPhase)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

section Caps

variable {g : ℝ → Space → Form Space} {S Q : ℝ}

/-- The clause of `depth:annular-wave` on the cap norms at one time t of `[0,S]`. The complex slice
spaces and norms of `st:fd039-1:cap-spaces` for the metric `g(t)` are `E₀`, `E_*`, `E₀ ∩ E_*` with
`D₁(t)`, `D₂(t) + ηZ₀(t)` and their sum. The coordinate norms agree too, and the comparison of the
geometric with the coordinate norms has the factors of the full interval `[0,S]`. -/
structure CapNorms (h : LeafMetrics g 0 S Q) (η : Ioc (0:ℝ) 1) (t : Icc 0 S) : Prop where
  energy_mem : ∀ z : CapSpaces.Pair ℂ, z ∈ firstSpace ℂ (leafMetric h t) ↔
    ∃ u : Energy, energyPair u = z
  /-- `N_{0,g(t)} = D₁(t)` and `N₀ = ‖·‖_{E₀}`. -/
  energy_size : ∀ u : Energy, firstSize (leafMetric h t) (energyPair u) = sizeOne (g t) u ∧
    firstSize LeafMetric.euclid (energyPair u) = ENNReal.ofReal ‖u‖
  graph_mem : ∀ z : CapSpaces.Pair ℂ, z ∈ graphSpace ℂ (leafMetric h t) ↔
    ∃ u : Graph η, graphPair u = z
  /-- `N_{*,g(t)} = D₂(t) + ηZ₀(t)` and `N_* = ‖·‖_{E_*}`. -/
  graph_size : ∀ u : Graph η, graphSize η (leafMetric h t) (graphPair u) =
      sizeTwo (g t) u + ENNReal.ofReal η * sizeZ (g t) (Graph.position u) ∧
    graphSize η LeafMetric.euclid (graphPair u) = ENNReal.ofReal ‖u‖
  inter_mem : ∀ z : CapSpaces.Pair ℂ,
    z ∈ firstSpace ℂ (leafMetric h t) ⊓ graphSpace ℂ (leafMetric h t) ↔
      ∃ u : Inter η, energyPair u.1.fst = z ∧ graphPair u.1.snd = z
  /-- The sum norms on the intersection. -/
  inter_size : ∀ u : Inter η, firstSize (leafMetric h t) (energyPair u.1.fst) +
        graphSize η (leafMetric h t) (graphPair u.1.snd) = sizeOne (g t) u.1.fst +
          (sizeTwo (g t) u.1.snd + ENNReal.ofReal η * sizeZ (g t) (Graph.position u.1.snd)) ∧
      firstSize LeafMetric.euclid (energyPair u.1.fst) +
        graphSize η LeafMetric.euclid (graphPair u.1.snd) = ENNReal.ofReal ‖u‖
  /-- The factor `Q^{5/4}` for `E₀`. -/
  energy_compare : ∀ u : Energy,
    sizeOne (g t) u ≤ ENNReal.ofReal (Q ^ (5/4:ℝ)) * ENNReal.ofReal ‖u‖ ∧
      ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal (Q ^ (5/4:ℝ)) * sizeOne (g t) u
  /-- The factor `10(1+4/√3)Q⁴(1+‖D_xg‖_{L^∞([0,S];L³(dx))})` for `E_*`. -/
  graph_compare : ∀ u : Graph η,
    sizeTwo (g t) u + ENNReal.ofReal η * sizeZ (g t) (Graph.position u) ≤ ENNReal.ofReal
        (10 * (1 + 4 / √3) * Q ^ 4 * (1 + (metricSlope g 0 S).toReal)) * ENNReal.ofReal ‖u‖ ∧
      ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal
        (10 * (1 + 4 / √3) * Q ^ 4 * (1 + (metricSlope g 0 S).toReal)) *
          (sizeTwo (g t) u + ENNReal.ofReal η * sizeZ (g t) (Graph.position u))

theorem cap_norms (h : LeafMetrics g 0 S Q) (hL : metricSlope g 0 S < ⊤) (η : Ioc (0:ℝ) 1)
    (t : Icc 0 S) : CapNorms h η t := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ := cap_spaces h ((slopeSup_eq h).trans_lt hL) η t
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,fun u => h.energy_norms hL t.2 u,fun u => h.graph_norms hL t.2 u⟩

end Caps

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The smallness condition contains `η ≤ 1`. -/
theorem eta_le_one {K : ℝ} (hK : 1 ≤ K) {q : Selected.Numbers}
    (h : max q.η q.β ≤ (40 * K * (10 ^ 4 * K ^ 2))⁻¹ / K) : q.η ≤ 1 := by
  have h₀ : 0 ≤ (40 * K * (10 ^ 4 * K ^ 2))⁻¹ := by positivity
  exact ((le_max_left _ _).trans h).trans ((div_le_self h₀ hK).trans (η₀_le_one hK))

/-- The normal record of the full product at the distortion `d_*` of the datum. -/
theorem normal_datum {P : Choices p} {q : Selected.Numbers} {Y : Selected.Datum P q} {z : Sizes}
    {I : Inputs P Y.input Y.threshold Y.S q.d z} (hI : I.toGeometry = Y.geometry) {d₀ : ℝ}
    (N : NormalRecord I d₀) : NormalRecord I q.d where
  comparison := by
    rw [hI]
    exact Y.compared
  gradient := N.gradient
  path := N.path

/-- **Lemma** `depth:annular-wave`. The constant `K_W` is chosen after the preparation P, the
distortion bound `d₀` and the lapse constant `C_ℓ`, and before the numbers q and the datum. The
sizes `(m,η,β)` of the inputs exist since the smallness condition contains `η ≤ 1`. The conclusions
are the fixed-face data at the comparison `Q = 2e^{2d_*}`, the wave estimates on every closed cut of
positive length, the agreement of the cap norms at every time of `[0,S]` and, for a majorant of
`b⁻¹|τ|` in `L²(dx)`, the evolution of every annular wave whose cap traces have the norms of
`E₀ ∩ E_*`. The bounds `0 < d₀ ≤ 1`, `d_* ≤ d₀`, `m ≤ 1` and the signed phase bounds at comparison
two are not used. -/
theorem annular_wave (P : Choices p) (d₀ : ℝ) {Cl : ℝ} (hC : 1 ≤ Cl) :
    ∃ (K : ℝ) (hK : 1 ≤ K), ∀ {q : Selected.Numbers}
      (hq : max q.η q.β ≤ (40 * K * (10 ^ 4 * K ^ 2))⁻¹ / K) (Y : Selected.Datum P q)
      (I : Inputs P Y.input Y.threshold Y.S q.d (q.sizes (eta_le_one hK hq))),
      I.toGeometry = Y.geometry →
      ∀ {k : RecordConstants}, k.distortion = d₀ → k.lapse = Cl → FaceRecords k I →
      ∃ hW : WaveData I.labelled (prefixConstant q.d) K q.ε q.M (40 * K * (10 ^ 4 * K ^ 2))⁻¹,
        (∀ W : Window Y.S, ∃ hc : CommonChart I.labelled W (prefixConstant q.d) K q.ε q.M
          (40 * K * (10 ^ 4 * K ^ 2))⁻¹, CutWaves hc) ∧
        (∀ t : Icc 0 Y.S,
          CapNorms hW.chart.leafMetrics (chartWeight (40 * K * (10 ^ 4 * K ^ 2))⁻¹) t) ∧
        ∀ {G : Space → ℝ}, MemLp G 2 volume →
          (∀ σ, ∀ t ∈ Icc 0 Y.S, ∀ x θ, (I.transported.b σ (t,x) θ)⁻¹ *
            |Optical.PhaseSlab.tau (I.transported.phase σ) (t,x) θ| ≤ G x) →
          ∀ (σ : Sign) {f : Space → ℂ}, Strichartz.Annular f →
            TraceNorms (fun x => wave (jointPhase I.labelled σ) f (initial I.labelled.toFramed,x))
              (fun x => partialD (I.labelled.setting I.labelled.full)
                (wave (jointPhase I.labelled σ) f) 0 (initial I.labelled.toFramed,x)) →
            AnnularEvolution hW.chart (wave (jointPhase I.labelled σ) f) := by
  obtain ⟨K,hK,h⟩ := exists_wave_norms P d₀ hC
  refine ⟨K,hK,?_⟩
  intro q hq Y I hI k hk hl R
  subst hk hl
  have hS : I.Scalar := Y.scalar_inputs ⟨Y.length.1,le_rfl⟩ rfl I hI
  have N := normal_datum hI R.normal
  have hW : WaveData I.labelled (prefixConstant q.d) K q.ε q.M (40 * K * (10 ^ 4 * K ^ 2))⁻¹ :=
    wave_data I N (h I R.normal.comparison R.angular R.lapse) hS hq
  refine ⟨hW,wave_cuts hW,fun t => cap_norms hW.chart.leafMetrics hW.chart.slope _ t,?_⟩
  intro G hG hb σ f hf hT
  exact annular_evolution hW σ hf (I.wave_source N.comparison σ hf hG
    fun y hy θ => hb σ y.1 hy.1 y.2 θ).2.2.1 hT

end Curvature.Strategy.PrefixWaves
