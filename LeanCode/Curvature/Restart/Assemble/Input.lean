import Curvature.ClassicalLapse.InitialCharts.Basic
import Curvature.WaveAtlas.Notation.Comparisons
import Curvature.WaveAtlas.Input
import Curvature.Restart.Charts

/-!
# The original end for the normal development

Theorem 132.13. No shrinking or dilation of the initial chart
enters these hypotheses. Finiteness of the square sum supplies
all weak partials in the chart norm, at every finite order.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Restart
open Harmonic (X)
open WaveAtlas (Layout Input)
open Weighted (MemWeighted exterior Region)
open Extension.Classical (MemW Wnorm)
open ClassicalLapse (EndData)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type*} {B : ℕ → ℝ} (P : Input L ι Λ M B) (α : ι)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 512

private theorem to_memW {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Region} {q : ℕ} {f : X → E} (hf : ContDiffOn ℝ ∞ f U)
    (h : Weighted.unweightedNorm U q f < ⊤) : MemW U q 2 f := by
  have hw := Weighted.classical_localSobolev
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl q))
  refine ⟨by norm_num,hw.weak,?_⟩
  rw [Wnorm,ENNReal.sum_lt_top]
  exact fun i _ => Weighted.unweightedNorm_finite_iff.mp h i

def originalEnd : EndData (P.datum α) where
  R := R
  Λ := Λ
  radius := L.R_ge
  Φ := L.Φ
  atlas := L.end_atlas
  compact := by rw [L.end_source,compl_compl]; exact L.compact
  target := L.end_target
  comparison := ⟨Subset.rfl,P.lower,by
    rintro y ⟨x,hx,rfl⟩
    exact (end_comparison (P.controlled α)).1 _ (L.Φ.map_source hx)⟩
  initial_g q := by
    have hc := WaveAtlas.derivative_smooth L.end_atlas (P.metric_smooth α)
    rw [L.end_target] at hc
    exact to_memW hc (ENNReal.add_lt_top.mp
      ((P.end_orders α q).trans_lt ENNReal.ofReal_lt_top)).1
  initial_k q := by
    have hc := WaveAtlas.array_smooth L.end_atlas (P.regular α)
    rw [L.end_target] at hc
    exact to_memW hc (ENNReal.add_lt_top.mp
      ((P.end_orders α q).trans_lt ENNReal.ofReal_lt_top)).2

theorem original_weighted :
    MemWeighted (exterior R) 2 (-1/2) (WaveAtlas.deviation L.Φ (P.g α)) ∧
    MemWeighted (exterior R) 1 (-3/2) (WaveAtlas.array L.Φ (P.k α)) := by
  have hh := L.mixed_mem (D := P.datum α) (P.mixed α)
  exact ⟨hh.1,hh.2.1⟩

end Curvature.Restart
