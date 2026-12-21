import Curvature.Graph.Ordered
import Curvature.Graph.Intrinsic.Recovery
import Curvature.Restart.Selected.Product
import Curvature.WaveAtlas.Construction

/-!
# A single time and a single sequence of sizes

Theorem 132.13. Choose the low parameters first. A change of
the higher caps above the displayed finite cutoff can affect
neither the interval nor the bound at the specified order.
-/
open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
open scoped Curvature.Weighted.Elliptic Curvature.Graph.Ordered.Banach
noncomputable section

namespace Curvature.Restart
open Graph
open Graph.Ordered (Parameters Solution)
open Graph.SmoothMap (rep)
open Graph.Clock (graphMap)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "R₁" => 𝓘(ℝ,ℝ)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type u} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    {p : Parameters Z} {O : Output Z P} {α : ι} (s : Solution p O α)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def duration (p : Parameters Z) (B : ℕ → ℝ) := p.width.{u,v} B / 2 / 2

theorem duration_pos (p : Parameters Z) (B : ℕ → ℝ) :
    0 < duration.{u,v} p B := half_pos (half_pos (p.width_pos.{u,v} B))

theorem inside (p : Parameters Z) (B : ℕ → ℝ) :
    Icc (0:ℝ) (duration.{u,v} p B) ⊆ Selected.interval.{u,v} p B := by
  intro t ht
  change -Selected.halfWidth.{u,v} p B < t ∧ t < Selected.halfWidth.{u,v} p B
  have hh := p.width_pos.{u,v} B
  have hl := ht.1
  have hr := ht.2
  unfold duration at hr
  unfold Selected.halfWidth
  constructor <;> linarith

theorem finite_dependence (p : Parameters Z) (q : ℕ) {n : ℕ}
    (hn : (((max 1 q : ℕ):ℝ)+3)/p.ε < (n:ℝ))
    {B B' : ℕ → ℝ} (h : ∀ i, 3 ≤ i → i ≤ n+3 → B i = B' i) :
    duration.{u,v} p B = duration.{u,v} p B' ∧
      Intrinsic.sizeCost Z B q = Intrinsic.sizeCost Z B' q := by
  have hc : (1:ℝ) ≤ (max 1 q : ℕ) := by exact_mod_cast le_max_left 1 q
  have h₀ : 4/p.ε < (n:ℝ) :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) p.shift.1.le) hn
  exact ⟨congrArg (fun w : ℝ => w / 2 / 2) (p.uniform.{u,v} h₀ h).2.2,
    Intrinsic.sizeCost_congr Z q p.shift hn h⟩

theorem family (Z : Plan L Λ M) {B₂ B₃ : ℝ} (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃) :
    ∃ p : Parameters Z, ∀ {B : ℕ → ℝ}, B 2 = B₂ → B 3 = B₃ →
      0 < duration.{u,v} p B ∧ (∀ q, 0 < Intrinsic.sizeCost Z B q) ∧
      ∀ {ι : Type u} (P : Input L ι Λ M B), Nonempty (∀ α, Solution p (Z.output P) α) := by
  obtain ⟨p,hp⟩ := Ordered.ordered.{u,v} Z h₂ h₃
  refine ⟨p,?_⟩
  intro B he hf
  exact ⟨duration_pos.{u,v} p B,Intrinsic.sizeCost_pos Z B,
    fun {_} P => ⟨fun α => Classical.choice ((hp he hf).2.2.2.2 (Z.output P) α)⟩⟩

end Curvature.Restart
