import Curvature.Exterior.PhaseSymbols
import Curvature.Exterior.SymbolJets
import Curvature.Exterior.Momentum
import Curvature.Exterior.PhaseValue
import Curvature.Exterior.Normalized
import Curvature.Exterior.WaveJets

/-!
# Scaled coefficient and phase bounds on one angular chart

Proposition 70.35 (`st:a16-exterior:phase`). The smallness constant
uses the order-two coefficient bound only. Norms for the momentum,
wave and difference of the two normals retain a further power of
the radius in the denominator.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Exterior.Phase.Chart

open Angular (Space)
open RoundJets (W Index)
open Momentum (domain defect)
open Normalized (b N NStar Ω)
open Optical.JetProducts (jet)

variable {Λ R R₀ S D₂ D ε : ℝ}

/-- The two inequalities follow separately from the summed coefficient estimate. -/
def Coefficients (d : ScaledPhase Λ R R₀ S) (i : ℕ) (D ε : ℝ) : Prop :=
  ∀ s ∈ d.J, ∀ Y ∈ ScaledPhase.D,
    jet i (fun y => d.h s y - 1) Y + jet i (fun y => d.a s y - 1) Y ≤ D*ε ∧
    jet i (WaveJets.kR d s) Y ≤ D*ε/R

def symbolCost (m : ℕ) (hΛ : 1 ≤ Λ) (hD : 1 ≤ D) :=
  max 1 (SymbolJets.estimate (m+1) hΛ hD).choose

def low (hΛ : 1 ≤ Λ) (h₂ : 1 ≤ D₂) := symbolCost 1 hΛ h₂

theorem one_le_symbolCost (m : ℕ) (hΛ : 1 ≤ Λ) (hD : 1 ≤ D) :
    1 ≤ symbolCost m hΛ hD := le_max_left ..

theorem one_le_low (hΛ : 1 ≤ Λ) (h₂ : 1 ≤ D₂) : 1 ≤ low hΛ h₂ := le_max_left ..

structure Bounds (d : ScaledPhase Λ R R₀ S) (m : ℕ) (P ε : ℝ) : Prop where
  small : ∀ c : Index, ∀ s ∈ d.J, ∀ w ∈ domain, ‖defect d c s w‖ ≤ 1/4
  momentum : ∀ c : Index, ∀ s ∈ d.J, ∀ w ∈ domain, jet m (defect d c s) w ≤ P*ε/R
  phase : ∀ c : Index, ∀ s ∈ d.J, ∀ w ∈ domain, jet m (PhaseValue.ρ d c (R*s)) w ≤ P*ε
  lapse : ∀ c : Index, ∀ s ∈ d.J, ∀ w ∈ domain, jet m (fun u => b d c s u - 1) w ≤ P*ε
  normal : ∀ c : Index, ∀ s ∈ d.J, ∀ w ∈ domain, jet m (N d c s + Ω c) w ≤ P*ε
  contrast : ∀ c : Index, ∀ s ∈ d.J, ∀ w ∈ domain, jet m (N d c s - NStar d c s) w ≤ P*ε/R
  regular : ∀ c : Index, ∀ s ∈ d.J, ∀ w ∈ domain,
    jet m (N d c s) w + jet m (fun u => (b d c s u)⁻¹) w ≤ P

structure Extras (d : ScaledPhase Λ R R₀ S) (P ε : ℝ) : Prop where
  wave : ∀ c : Index, ∀ s ∈ d.J, ∀ w ∈ domain, jet 4 (WaveJets.wave d c s) w ≤ P*ε/R
  contrast : ∀ c : Index, ∀ s ∈ d.J, ∀ w ∈ domain, jet 1 (N d c s - NStar d c s) w ≤ P*ε/R

end Curvature.Exterior.Phase.Chart
