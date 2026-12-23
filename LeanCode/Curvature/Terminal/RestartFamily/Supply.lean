import Curvature.Restart.Assemble
import Curvature.Terminal.RestartFamily.Uniform
import Curvature.Terminal.RestartFamily.Witness

/-!
# One common supply for all restarts of a family

For `st:fd208-1:restart-family`. One development is given for each endpoint of a set bounded by
`b`, with common bounds before the endpoints. The index set consists of all pairs of an endpoint
`e` and an earlier time `s`. The pulled back leaf data on the original labels have one controlled
atlas, one mixed bound and one bound for each order, all chosen before the index. The theorem on
the common forward development then gives one width and one sequence of bounds for the
developments which start from any of these data.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.RestartFamily

open ClassicalLapse (EndData InitialCharts)
open Green (endCap)
open Harmonic (X metricMatrix)
open Restart (Realized)
open Restart.NormalBounds (smaller tail tail_large)
open Weighted (MemWeighted exterior)

local notation "S₃" => 𝓘(ℝ,X)

universe u v₁ v₂ w

variable {D : MaximalData.{u}} {𝓓 : Set ℝ} (W : ∀ e : 𝓓, Witness.{u,v₁,v₂,w} D e)

/-- The pairs of an endpoint and an earlier time. -/
abbrev Restarts := Σ e : 𝓓, {s : (W e).J // s.val < e}

/-- The metrics of the leaves in the original labels. -/
def metrics (a : Restarts W) : BilinearField S₃ D.M := (W a.1).dev.product.metric a.2.val.val

/-- The second forms of the leaves in the original labels. -/
def seconds (a : Restarts W) : BilinearField S₃ D.M :=
  (W a.1).dev.product.second (W a.1).dev.space a.2.val.val

variable {W} (H : EndData D)
    (hω : MemWeighted (exterior H.R) 2 (-1/2) (WaveAtlas.deviation H.Φ D.g))
    (hσ : MemWeighted (exterior H.R) 1 (-3/2) (WaveAtlas.array H.Φ D.k))
    (h₀ : 𝓓 ⊆ Ioi 0) {b : ℝ} (hb : ∀ e ∈ 𝓓, e ≤ b) {κ : ℝ} (hκ : 0 ≤ κ) {A : ℕ → ℝ}
    (hA : ∀ q, 0 ≤ A q) (hW : ∀ e, (W e).Bounded κ A)
include hω hσ h₀ hb hκ hA hW

/-- **The common supply.** All pulled back leaf data before the endpoints have smooth admissible
developments on one closed interval `[0,a]`, with one sequence of bounds. -/
theorem common_supply : ∃ (a : ℝ) (B : ℕ → ℝ), 0 < a ∧ (∀ q, 0 ≤ B q) ∧
    ∀ (e : 𝓓) (s : (W e).J), s.val < e → Realized ((W e).dev.labelledDatum s) a B := by
  obtain ⟨C⟩ := H.initial_charts
  letI := H.noncompact
  have hN (e : 𝓓) := (W e).dev.normal_bounds (W e).clock H hω hσ (h₀ e.property) hκ hA
    (fun s hs => (Restart.label_norm (W e).dev s).trans_le (hW e s hs).1)
    (fun s hs q => (Restart.label_size (W e).dev s q).trans_le ((hW e s hs).2 q)) C
    (W e).carrier (hb e e.property)
  have ht (a : Restarts W) : a.2.val.val ∈ Ico 0 a.1.val :=
    ⟨(W a.1).J.nonneg a.2.val.property,a.2.property⟩
  have hR := tail_large H
  have hcover := uniform_cover (g := metrics W) (k := seconds W) C (endCap H.Φ (tail H+3))
    fun a i => (hN a.1).pointwise a.2.val.val (ht a) i
  have hend := uniform_end (g := metrics W) (k := seconds W) C
    (fun a => (hN a.1).end_metric a.2.val.val (ht a))
    (fun a q => ((hN a.1).ordinary a.2.val.val (ht a) q).2.2)
    fun a => ⟨(hN a.1).weighted.metric _ a.2.val.property,
      (hN a.1).weighted.second _ a.2.val.property,(hN a.1).weighted.bound _ a.2.val.property⟩
  obtain ⟨N,L,Λ,M,B,P,-,-,hP,-⟩ := Entry.fixed_input (g := metrics W) (k := seconds W)
    (fun a => ((W a.1).dev.labelledDatum a.2.val).metric)
    (fun a => ((W a.1).dev.labelledDatum a.2.val).complete)
    (fun a => ((W a.1).dev.labelledDatum a.2.val).regular)
    (fun a => ((W a.1).dev.labelledDatum a.2.val).symmetric)
    (fun a => ((W a.1).dev.labelledDatum a.2.val).constraints)
    H.radius hR H.atlas H.target (H.caps hR).2.1 (H.caps (hR.trans (by linarith))).2.1
    hcover hend
  obtain ⟨w,Q,h⟩ := Restart.common_on_atlas L P.toSeed P.size
  obtain ⟨hw,hQ,-,hr⟩ := h B P.higher
  refine ⟨w B/2,Q B,half_pos hw,fun q => (hQ q).le,fun e s hs => ?_⟩
  have he : P.datum ⟨e,s,hs⟩ = (W e).dev.labelledDatum s := hP ⟨e,s,hs⟩
  exact he ▸ hr P ⟨e,s,hs⟩

end Curvature.Terminal.RestartFamily
