import Curvature.Restart.Assemble.Core
import Curvature.Restart.Assemble.Result
import Curvature.Restart.Assemble.Input
import Curvature.Restart.Assemble.Time
import Curvature.Restart.NormalBounds
import Curvature.Restart.SeedAtlas

/-!
# Common forward smooth development on a fixed atlas

Theorem 132.13. The hypotheses on an individual member needed for
the normal-coordinate estimates are obtained after the construction
of its normalized development, with the time and sizes already fixed.
-/
open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
open scoped Curvature.Weighted.Elliptic Curvature.Graph.Ordered.Banach
noncomputable section

namespace Curvature.Restart.GraphSlab
open Graph
open Graph.Ordered (Parameters Solution)
open Graph.SmoothMap (rep)
open Graph.Clock (graphMap)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓡∂ 4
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

open TimeCut (restricted)
open Temporal (inclusion ProductConclusion)
variable {b : ℝ} (hb : 0 < b) (hJ : Icc (0:ℝ) b ⊆ Selected.interval.{u,v} p B)

include s in
theorem realized : Realized (P.datum α) (duration.{u,v} p B) (Intrinsic.sizeCost Z B) := by
  have hb' := duration_pos.{u,v} p B
  have hJ' := inside.{u,v} p B
  let H := Selected.product s
  let C := cut H hb' hJ'
  letI := C.charts
  letI := C.manifold
  letI := sliceCharts H hb' hJ'
  letI := sliceManifold H hb' hJ'
  obtain ⟨F,D,hd,hp,hh⟩ := leaves s hb' hJ'
  have he := original_weighted P α
  obtain ⟨ha,hw⟩ := D.closed_end_atlas hd (originalEnd P α) he.1 he.2 hb' rfl
    (Intrinsic.sizeCost_pos Z B 0).le (fun j => (Intrinsic.sizeCost_pos Z B j).le)
    (fun t _ => (normal_bounds D t hh).1) (fun t _ => (normal_bounds D t hh).2)
  exact realize D hd rfl ha hp hw hh

end Curvature.Restart.GraphSlab

namespace Curvature.Restart
open Graph
open Graph.Ordered (Parameters Solution)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
local notation "S" => 𝓘(ℝ,X)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} (L : Layout Y r R N)

theorem common_development [MeasurableSpace Y] [BorelSpace Y] (seed : SeedAtlas L Λ) (hm : 0 ≤ M) {B₂ B₃ : ℝ}
    (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃) :
    let Z := Plan.fixed L seed.lower hm
    ∃ p : Parameters Z, ∀ {B : ℕ → ℝ}, B 2 = B₂ → B 3 = B₃ →
      0 < p.width.{u,v} B / 2 ∧ 0 < duration.{u,v} p B ∧
      (∀ q, 0 < Intrinsic.sizeCost Z B q) ∧
      ∀ {ι : Type u} (P : Input L ι Λ M B), ∀ α : ι,
        Realized (P.datum α) (duration.{u,v} p B) (Intrinsic.sizeCost Z B) := by
  intro Z
  obtain ⟨p,hp⟩ := family.{u,v} Z h₂ h₃
  refine ⟨p,?_⟩
  intro B he hf
  obtain ⟨ht,hh,hs⟩ := hp he hf
  refine ⟨half_pos (p.width_pos.{u,v} B),ht,hh,?_⟩
  intro ι P α
  obtain ⟨sol⟩ := hs P
  exact GraphSlab.realized (sol α)

/-- No measurable structure on the label manifold has to be chosen
by the input family. The bound at each order and the duration are
invariant under all later changes of the cap sequence. -/
theorem common_on_atlas (seed : SeedAtlas L Λ) (hm : 0 ≤ M) :
    ∃ (a : (ℕ → ℝ) → ℝ) (H : (ℕ → ℝ) → ℕ → ℝ),
      ∀ B : ℕ → ℝ, (∀ j, 0 ≤ B j) →
        0 < a B ∧ (∀ q, 0 < H B q) ∧
        (∀ q, ∃ n : ℕ, ∀ B' : ℕ → ℝ, (∀ j, 0 ≤ B' j) →
          (∀ i ≤ n, B i = B' i) → a B = a B' ∧ H B q = H B' q) ∧
        ∀ {ι : Type u} (P : Input L ι Λ M B), ∀ α : ι,
          Realized (P.datum α) (a B/2) (H B) := by
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  let Z := Plan.fixed L seed.lower hm
  have hall (b₂ b₃ : ℝ) := common_development.{u,v} L seed hm
    (le_max_left (0:ℝ) b₂) (le_max_left (0:ℝ) b₃)
  let p := fun b₂ b₃ => (hall b₂ b₃).choose
  let a := fun B : ℕ → ℝ => (p (B 2) (B 3)).width.{u,v} B / 2
  refine ⟨a,Intrinsic.sizeCost Z,?_⟩
  intro B hB
  have he := (hall (B 2) (B 3)).choose_spec (B := B) (max_eq_right (hB 2)).symm
    (max_eq_right (hB 3)).symm
  refine ⟨he.1,he.2.2.1,?_,he.2.2.2⟩
  intro q
  let p₀ := p (B 2) (B 3)
  obtain ⟨n,hn⟩ := exists_nat_gt ((((max 1 q : ℕ):ℝ)+3)/p₀.ε)
  refine ⟨n+3,?_⟩
  intro B' _ hh
  have step := finite_dependence.{u,v} p₀ q hn (B := B) (B' := B') (fun i _ => hh i)
  refine ⟨?_,step.2⟩
  unfold a
  rw [← hh 2 (by omega),← hh 3 (by omega)]
  exact (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp step.1

end Curvature.Restart
