import Curvature.Graph.SmoothMap.Cover
import Curvature.Graph.Coefficients.Rows

/-!
# Uniform constants for the mean curvature map

In `st:fd030-3:smooth-map`, all quantitative estimates need only
the first three coefficient bounds. The choice of charts and the
bounds are fixed before choosing any member of the family.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan Output)
open Weighted.Elliptic (JacobiData)
open CoefficientFormula (leading lower)
local notation "I" => 𝓘(ℝ,X)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type u} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A)
    {δ : ℝ} (D : JacobiData Y)
    (he : D.endChart = Z.E.Φ) (hr : D.core.R₀ = Z.params.R)
    (hd : δ ∈ Ico (-1/2:ℝ) 0) (hs : -1/2 < δ) (d : D.Member (P.metric α) (P.k α))
    (hc : Z.E.Controlled (P.g α) Z.params.Λ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Graph.Coefficients (rowCost rowDepth row_congr)

def ρ (Z : Plan L Λ M) (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0) :=
  chartRadius Z.selection D hd Z.params.Λ (Strip.width Z) (FirstJets.slope Z.c.C Z.c.a)

def U (Z : Plan L Λ M) (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0) :=
  Rectangle.openSet (D.core.XSpace δ) (Strip.width Z / 4) (ρ Z D hd)

def D₁ (Z : Plan L Λ M) (B : ℕ → ℝ) (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0) :=
  first Z.selection D hd Z.params.Λ (Strip.width Z) (FirstJets.slope Z.c.C Z.c.a)
    (rowCost.{u,v} Z B (1/2-δ))

def D₂ (Z : Plan L Λ M) (B : ℕ → ℝ) (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0) :=
  secondCostOn Z.selection D hd Z.params.Λ (Strip.width Z) (FirstJets.slope Z.c.C Z.c.a)
    (rowCost.{u,v} Z B (1/2-δ))

def M₁ (Z : Plan L Λ M) (B : ℕ → ℝ) (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0) :=
  countCost Z.selection D hd Z.params.Λ * D₁.{u,v} Z B D hd

def M₂ (Z : Plan L Λ M) (B : ℕ → ℝ) (D : JacobiData Y) (hd : δ ∈ Ico (-1/2:ℝ) 0) :=
  countCost Z.selection D hd Z.params.Λ * D₂.{u,v} Z B D hd

def depth (δ : ℝ) := max (rowDepth (1/2-δ) 0) (max (rowDepth (1/2-δ) 1) (rowDepth (1/2-δ) 2))

omit [NoncompactSpace Y] in
theorem ρ_pos (Z : Plan L Λ M) : 0 < ρ Z D hd :=
  radius_pos (Strip.positive Z) (FirstJets.slope_pos Z.c.C_ge Z.c.a)
    (Labels.one_le_constant Z.selection D hd Z.params.Λ)

omit [NoncompactSpace Y] in
theorem U_open (Z : Plan L Λ M) : IsOpen (U Z D hd) := Rectangle.openSet_open _ _ _

omit [NoncompactSpace Y] in
theorem zero_mem (Z : Plan L Λ M) : 0 ∈ U Z D hd :=
  rectangle_zero Z.selection D hd Z.params.Λ (Strip.positive Z) (FirstJets.slope_pos Z.c.C_ge _)

theorem D₁_ge (Z : Plan L Λ M) (B : ℕ → ℝ) : 1 ≤ D₁.{u,v} Z B D hd := le_max_left _ _
theorem D₂_ge (Z : Plan L Λ M) (B : ℕ → ℝ) : 1 ≤ D₂.{u,v} Z B D hd := le_max_left _ _

omit [NoncompactSpace Y] in
theorem count_ge (Z : Plan L Λ M) : 1 ≤ countCost Z.selection D hd Z.params.Λ := by
  have hh : 1 ≤ Fintype.card (Labels.Index Z.selection) := Fintype.card_pos
  exact one_le_mul_of_one_le_of_one_le (Labels.one_le_constant _ _ _ _) (by exact_mod_cast hh)

theorem M₁_ge (Z : Plan L Λ M) (B : ℕ → ℝ) : 1 ≤ M₁.{u,v} Z B D hd :=
  one_le_mul_of_one_le_of_one_le (count_ge D hd Z) (D₁_ge D hd Z B)

theorem M₂_ge (Z : Plan L Λ M) (B : ℕ → ℝ) : 1 ≤ M₂.{u,v} Z B D hd :=
  one_le_mul_of_one_le_of_one_le (count_ge D hd Z) (D₂_ge D hd Z B)

theorem bounds_congr (Z : Plan L Λ M) {B B' : ℕ → ℝ}
    (h : ∀ j, 3 ≤ j → j ≤ depth δ → B j = B' j) :
    M₁.{u,v} Z B D hd = M₁.{u,v} Z B' D hd ∧ M₂.{u,v} Z B D hd = M₂.{u,v} Z B' D hd := by
  have he (n) (hn : rowDepth (1/2-δ) n ≤ depth δ) :=
    row_congr.{u,v} (B := B) (B' := B') Z (1/2-δ) n (fun j hj hj' => h j hj (hj'.trans hn))
  simp only [M₁,M₂,D₁,D₂,first,secondCostOn,firstCost,secondCost,
    he 0 (le_max_left _ _),he 1 ((le_max_left _ _).trans (le_max_right _ _)),
    he 2 ((le_max_right _ _).trans (le_max_right _ _)),and_self]

end Curvature.Graph.SmoothMap
