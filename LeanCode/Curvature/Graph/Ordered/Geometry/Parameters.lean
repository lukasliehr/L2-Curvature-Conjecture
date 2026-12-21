import Curvature.Graph.FirstJets.Basic
import Curvature.Graph.SmoothMap.Labels.Estimates
import Curvature.Graph.Strip.Basic

/-!
# Width and radii for the ordered graphs

For `st:a15-graph:ordered` the width uses only the chosen wave
geometry. The height bound and the subsequent radius use the
common auxiliary data. No family member enters these choices.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Ordered

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Weighted.Elliptic (JacobiData)
open FirstJets (Ch Ch_pos slope)
open Labels (read working extended)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}

variable (Z : Plan L Λ M)

def T := min (Z.c.a/8) (min (r/(128*Z.c.C)) (1/(8*Z.c.C)))

theorem T_pos : 0 < T Z := by
  have ha := Z.c.a_pos
  have hr := L.r_mem.1
  have hc := zero_lt_one.trans_le Z.c.C_ge
  unfold T
  positivity

theorem T_lt : T Z < Z.c.a/2 :=
  (min_le_left _ _).trans_lt (by linarith [Z.c.a_pos])

theorem T_control : Z.c.C * T Z ≤ min (r/128) (1/8) := by
  have h := zero_lt_one.trans_le Z.c.C_ge
  have hr : T Z ≤ r/(128*Z.c.C) := (min_le_right _ _).trans (min_le_left _ _)
  have hc : T Z ≤ 1/(8*Z.c.C) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hr hc
  exact le_min (by linarith) (by linarith)

theorem T_le_strip : T Z ≤ Strip.width Z := by
  have h := zero_lt_one.trans_le Z.c.C_ge
  have h₀ := (T_control Z).trans (min_le_left _ _)
  have h₁ := (T_control Z).trans (min_le_right _ _)
  rw [Strip.width]
  have hh : 4*T Z ≤ min Z.c.a (min Z.c.aW
      (min (r/(8*Z.c.C)) (min (Z.params.R'/(2*Z.c.C)) (1/Z.c.C)))) := by
    have ha : T Z ≤ Z.c.a/8 := min_le_left _ _
    simp only [le_min_iff]
    refine ⟨by linarith [Z.c.a_pos],by linarith [Z.c.twice_lt,Z.c.T_lt,Z.c.T_mem.1],?_,?_,?_⟩
    · rw [le_div_iff₀ (by positivity)]
      linarith [L.r_mem.1]
    · rw [le_div_iff₀ (by positivity)]
      linarith [Z.params.R_ge,Z.params.end_ge]
    · rw [le_div_iff₀ h]
      linarith
  linarith only [hh]

variable [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (D : JacobiData Y) {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0)

def heightCost := 2 * Labels.constant Z.selection D hd Z.c.C

theorem heightCost_one : 1 ≤ heightCost Z D hd := by
  unfold heightCost
  linarith [Labels.one_le_constant Z.selection D hd Z.c.C]

def radius (ρs : ℝ) :=
  min ρs (min (T Z/(4*heightCost Z D hd))
    (min (1/(2*Z.c.C ^ 2 * heightCost Z D hd)) (1/(3*Ch Z.c.C Z.c.a * heightCost Z D hd))))

theorem radius_pos {ρs : ℝ} (hρ : 0 < ρs) : 0 < radius Z D hd ρs := by
  have ht := T_pos Z
  have h := zero_lt_one.trans_le (heightCost_one Z D hd)
  have hc := zero_lt_one.trans_le Z.c.C_ge
  have hp := Ch_pos Z.c.C_ge Z.c.a
  unfold radius
  positivity

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000

theorem sub (ρs : ℝ) :
    Rectangle.openSet (D.core.XSpace δ) (T Z/4) (radius Z D hd ρs) ⊆
      Rectangle.openSet (D.core.XSpace δ) (Strip.width Z/4) ρs :=
  fun _ hz => ⟨hz.1.trans_le (by linarith [T_le_strip Z]),hz.2.trans_le (min_le_left _ _)⟩

end Curvature.Graph.Ordered
