import Curvature.WaveAtlas.Construction.Constants
import Curvature.WaveAtlas.Restricted
import Curvature.WaveAtlas.Assignments

/-!
# One enlargement and parameter tuple for all members

The choices of Step 1 of Theorem 132.29 are made from the fixed
layout, Λ and M. The control constant dominates all estimates for
the shorter slab, including both spatial and time derivatives of
the maps in both directions.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas.Construction

open Harmonic (X)
local notation "S₃" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}

namespace Constants
variable (c : Constants L Λ M)

def C := max (max (max 1 (restrictedBound r Λ M)) (max (2*Λ) c.S))
  (max (max (Forms.K₂ (2*Λ) c.J) (Forms.C₂ (2*Λ) c.J))
    ((1 + Flow.c Λ) * (1 + Flow.E Λ c.T c.J)))

theorem C_ge : 1 ≤ c.C :=
  ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

theorem C_restricted : restrictedBound r Λ M ≤ c.C :=
  ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

theorem C_lambda : 2*Λ ≤ c.C :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)

theorem C_end : c.S ≤ c.C :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)

theorem C_second : Forms.K₂ (2*Λ) c.J ≤ c.C :=
  ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)

theorem C_comparison : Forms.C₂ (2*Λ) c.J ≤ c.C :=
  ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)

theorem C_maps :
    Flow.c Λ ≤ c.C ∧ Flow.E Λ c.T c.J ≤ c.C ∧ Flow.E Λ c.T c.J * Flow.c Λ ≤ c.C := by
  have hh : (1 + Flow.c Λ) * (1 + Flow.E Λ c.T c.J) ≤ c.C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hc := speed_pos c.lower
  have he : 0 < Flow.E Λ c.T c.J := Real.exp_pos _
  have hp := mul_pos hc he
  exact ⟨by linarith,by linarith,by linarith⟩

end Constants

variable [IsManifold S₃ ∞ Y]

structure Plan (L : Layout Y r R N) (Λ M : ℝ) where
  c : Constants L Λ M
  H : ℝ
  band : Band L H
  choice : Choice band.layout (H+6)

namespace Plan
variable (Z : Plan L Λ M)

abbrev E := Z.band.layout
def D := Assignments.ofChoice Z.band Z.choice

def params : CollarParameters :=
  Z.choice.parameters Z.c.C_ge Z.c.C_ge Z.c.a_mem (by linarith)

def selection : Selection Z.params Z.E :=
  Z.choice.selection Z.c.C_ge Z.c.C_ge Z.c.a_mem (by linarith)

theorem params_eq :
    Z.params.r = r ∧ Z.params.R = Z.H ∧ Z.params.N = Z.band.list.card ∧
    Z.params.Nstar = Z.choice.chosen.card ∧ Z.params.R' = Z.H+6 ∧
    Z.params.Λ = Z.c.C ∧ Z.params.M = Z.c.C ∧ Z.params.a = Z.c.a :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem end_ge : R+5 ≤ Z.params.R := Z.band.large

variable [T2Space Y] [NoncompactSpace Y]

def fixed (L : Layout Y r R N) (hΛ : 1 ≤ Λ) (hm : 0 ≤ M) : Plan L Λ M :=
  let H := L.band.choose
  let W := (L.band.choose_spec).some
  ⟨Constants.choose L hΛ hm,H,W,(W.layout.choose_charts (H+6)).some⟩

variable [SecondCountableTopology Y] [ConnectedSpace Y] {A : Type*} {B : ℕ → ℝ}
    (P : Input L A Λ M B)

def extension (j : Fin Z.params.N) : ChartExtension (Z.E.φ j) :=
  Z.band.extension P.extension j

theorem atlas (α : A) :
    Z.E.Controlled (P.g α) Z.params.Λ ∧ Z.E.MixedBound (P.g α) (P.k α) Z.params.M := by
  obtain ⟨_,hg,hm,_⟩ := P.restricted α Z.band.enlarged
  have he := ENNReal.ofReal_le_ofReal Z.c.C_restricted
  exact ⟨hg.increase Z.c.C_restricted,zero_le_one.trans Z.c.C_ge,
    fun i => (hm.core i).trans he,hm.exterior.trans he⟩

end Plan
end Curvature.WaveAtlas.Construction
