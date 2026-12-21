import Curvature.Registration.ReferenceSlab.Phase
import Curvature.Cartan.Represented.Phase

/-!
# Branches and source times

A source chooses among fixed full phases. Each homogeneous source
is born at zero. The same source time, phase and time orientation
are used in the mask and in the restricted face measure.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Angular (Sphere)
universe u v
variable {terminal : Bool} {n : ℕ} {R : UnitSlab.{u} terminal}

structure UnitSources (ph : Fin n → UnitPhase R) where
  Γ : Type v
  [measurable : MeasurableSpace Γ]
  ν : Measure Γ
  [sigma : SigmaFinite ν]
  branch : Γ → Fin n
  branch_measurable : Measurable branch
  birth : Γ → R.J
  birth_measurable : Measurable birth
  homogeneous : Set Γ
  homogeneous_birth : ∀ γ ∈ homogeneous, (birth γ).val = 0

namespace UnitSources

attribute [instance] measurable sigma

variable {ph : Fin n → UnitPhase R} (G : UnitSources ph)

abbrev phase (γ : G.Γ) := ph (G.branch γ)

abbrev cut (γ : G.Γ) := UnitTime.cut terminal (G.birth γ)

def faceMeasure (γ : G.Γ) (θ : Sphere) (v : ℝ) : Measure ((G.phase γ).face θ v) :=
  ((G.phase γ).μL θ v).restrict {p | R.τ p.val ∈ interior (G.cut γ)}

/-- Equality is only needed on the cut. In particular extending the
phase by its full value away from the cut is allowed. -/
structure Retains {C₀ : ℝ} (P : Cartan.PhaseFamily R.cartan C₀ G.ν) : Prop where
  interval : P.interval = R.J.carrier
  sign : ∀ γ, P.sign γ = UnitTime.sign terminal
  birth : ∀ γ, P.birth γ = G.birth γ
  u : ∀ γ θ p, R.τ p ∈ G.cut γ → P.u γ θ p = (G.phase γ).u θ p
  b : ∀ γ θ p, R.τ p ∈ interior (G.cut γ) → P.B γ θ p = (G.phase γ).b θ p
  L : ∀ γ θ p, R.τ p ∈ interior (G.cut γ) → P.L γ θ p = (G.phase γ).L θ p

theorem Retains.cut_eq {C₀ : ℝ} {P : Cartan.PhaseFamily R.cartan C₀ G.ν}
    (h : G.Retains P) (γ : G.Γ) : P.cut γ = G.cut γ := by
  rw [Cartan.PhaseFamily.cut,h.interval,h.sign,h.birth]
  rfl

end UnitSources
end Curvature.Registration
