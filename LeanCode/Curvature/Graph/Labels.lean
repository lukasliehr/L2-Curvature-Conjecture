import Curvature.Graph.Labels.Estimates
import Curvature.Graph.Labels.Transfer

/-!
# Label estimates and scalar transfer at the shifted weight

Part 6, `st:fd030-3:labels`. The real constant works simultaneously
for the working and enlarged charts, the weighted height, and every
ordering of the measurable transfer. Compact chart restriction is
given by `compact_ball_restriction` with its chart-dependent bound.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Labels
open Harmonic (X volumeMeasure)
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} (S : Selection p E)
    {Λ δ : ℝ} (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0)

def cost (Λ : ℝ) :=
  estimateCost S D hd Λ + D.core.lowBudget D.Λ hd + transferCost S D Λ δ

def constant (Λ : ℝ) := 1 + (cost S D hd Λ).toReal

theorem one_le_constant (Λ : ℝ) : 1 ≤ constant S D hd Λ :=
  le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem cost_le (Λ : ℝ) : cost S D hd Λ ≤ ENNReal.ofReal (constant S D hd Λ) := by
  have ht : cost S D hd Λ < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨estimateCost_finite S D hd Λ,D.core.lowBudget_finite D.Λ hd⟩,
      transferCost_finite S D Λ δ⟩
  rw [constant,ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ht.ne]
  exact le_add_self

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable (he : D.endChart = E.Φ) (hr : D.core.R₀ = p.R)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (hc : E.Controlled g Λ)

include he hr d hc

theorem estimates (u : D.core.XSpace δ) :
    ∃! v : Y → ℝ, ContMDiff I 𝓘(ℝ,ℝ) 1 v ∧ v =ᵐ[volumeMeasure hg] D.core.reprX u ∧
      (∀ i, size (patch S i) δ (read S i v) ≤ size (larger S i) δ (read S i v) ∧
        size (larger S i) δ (read S i v) ≤ ENNReal.ofReal (constant S D hd Λ) * ‖u‖ₑ) ∧
      eLpNorm ((larger S none).weighted (-δ) (read S none v)) ⊤ (larger S none).μ ≤
        ENNReal.ofReal (constant S D hd Λ) * ‖u‖ₑ ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 3*p.R'-1 ≤ R ∧
        ∀ x : X, R < ‖x‖ → ‖Sobolev.classicalGradient (read S none v) x‖ < ε := by
  obtain ⟨v,⟨hv,ha⟩,hu⟩ := representative D hd d u
  refine ⟨v,⟨hv,ha,fun i => ?_,?_,end_decay S D he hr d hc hd u hv ha⟩,
    fun _ hw => hu _ ⟨hw.1,hw.2.1⟩⟩
  · obtain ⟨h₁,h₂⟩ := chart_estimates S D he hr hd d hc u hv ha i
    exact ⟨h₁,h₂.trans (mul_le_mul_left ((le_self_add.trans le_self_add).trans
      (cost_le S D hd Λ)) _)⟩
  · exact (weighted_height S D he hr hd d u hv ha).trans
      (mul_le_mul_left ((le_add_self.trans le_self_add).trans (cost_le S D hd Λ)) _)

theorem scalar_transfer (rank : Index S ↪ ℕ) (q : Index S → X → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (q i) (patch S i).μ) :
    d.atlas.yNorm δ (transfer S rank q) ≤ ENNReal.ofReal (constant S D hd Λ) *
      ∑ i, (patch S i).size (1/2-δ) 2 (q i) :=
  (transfer_bound S rank D he hr d hc δ q hm).trans
    (mul_le_mul_left (le_add_self.trans (cost_le S D hd Λ)) _)

end Curvature.Graph.Labels
