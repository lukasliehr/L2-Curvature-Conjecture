import Curvature.WaveAtlas.WaveChart.Product
import Curvature.WaveAtlas.WaveChart.Metric
import Curvature.WaveAtlas.WaveChart.Charts

/-!
# The wave-chart part of the collar

Steps 2–4 of `st:a15-collar:wave`. Supply the product restriction,
the ball and end coordinates, and their estimates. The end norm
estimate uses the observed equality of the chart metric with the
assigned filled metric.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
open TopologicalSpace
noncomputable section

namespace Curvature.WaveAtlas
open Harmonic (X)
open Einstein (point spacetime spacePart metric Sym)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
open NormalFoliation (Data)
open Weighted (exterior)
local notation "R₁" => 𝓘(ℝ,ℝ)

namespace WaveChart

variable {p : CollarParameters} {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {R Λ M T J : ℝ} {N : ℕ} {L : Layout Y p.r R N}
    {E : Layout Y p.r p.R p.N} {A : Type*} {B : ℕ → ℝ} {P : Input L A Λ M B}
    {C : Cutoffs L} {Q : PatchFamily P C T J} {α : A}

def make (D : Assignments L E) (H : Q.Product p.a p.a_mem.1 α)
    (hT : 2*p.a < T) (hc : Flow.c Λ*T ≤ p.r/32) (hR : p.R' = p.R+6)
    (hL : 2*Λ ≤ p.Λ) (hK : Forms.K₂ (2*Λ) J ≤ p.Λ) (hC : Forms.C₂ (2*Λ) J ≤ p.Λ) :
    WaveChart D H where
  d := restrict p H.d
  vacuum := restricted_vacuum H
  clock_wave := restricted_wave H
  initial_lapse := H.unit
  initial_metric := H.first
  initial_second := restricted_second H
  lapse q := (product_bounds H hT hL hK hC q.1 q.2).1
  second s x := (product_bounds H hT hL hK hC s x).2.1
  comparison s x := (product_bounds H hT hL hK hC s x).2.2
  wave i := ballMap D H hT hc i
  agrees _ _ := consistent D H hT hc
  local_image := ball_image D H hT hc
  local_region i := entry_region D H (some i) (E.inner_open i) hT hc (D.inner_subset i) hL
  globalWave := endMap D H hT hc hR
  end_image := end_target D H hT hc hR
  end_region s _ hy := entry_region D H none (E.endPatch_open p.R') hT hc
    (end_domain D hR).le hL (end_target D H hT hc hR s hy)
  displacement s _ hx := end_drift D H hT hc hR s hx
  local_metric i := entry_agrees D H (some i) (E.inner_open i) hT hc (D.inner_subset i)
  global_metric s _ hy := entry_agrees D H none (E.endPatch_open p.R') hT hc
    (end_domain D hR).le (end_target D H hT hc hR s hy)
  global_agrees := entry_agrees D H none (E.endPatch_open p.R') hT hc (end_domain D hR).le
  local_labels := ball_labels D H hT hc
  global_labels := end_labels D H hT hc hR
  metric_restrict _ _ := rfl
  lapse_restrict _ _ _ := rfl

end WaveChart
end Curvature.WaveAtlas
