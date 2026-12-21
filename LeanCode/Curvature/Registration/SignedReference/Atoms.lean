import Curvature.Registration.ReferenceSlab.Labels
import Curvature.Cartan.Represented.Joint

/-!
# Common spectral sources for all signed entries

For item (4) of `st:fm188-1:signed-reference`, the closed mask acts
on the entire differentiated integrand. The same coefficient and
profile are used on all compact sets and for all four directions.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

open Angular (Sphere σ)
open Harmonic (X)
open Cartan (Coefficients)
local notation "A" => 𝓡∂ 4

variable {terminal : Bool} {n : ℕ} {R : UnitSlab terminal}
    {ph : Fin n → UnitPhase R} (G : UnitSources ph)

/-- The weighted frequency class and its single product-measurable
representative, with the supplied joint radial transform. -/
structure UnitCoefficient where
  c : Coefficients G.ν
  strong : StronglyMeasurable c.z
  f : G.Γ × X → ℂ
  measurable : Measurable f
  rep : ∀ᵐ γ ∂G.ν, ⇑(c.z γ) =ᵐ[volume] Atoms.Radial.W.weight (fun ξ => f (γ,ξ))
  profile : Cartan.Plancherel.Joint c

namespace UnitCoefficient

variable {G} (Q : UnitCoefficient G)

def field (a : Slot) (z : G.Γ × Sphere) (p : R.M) : ℂ :=
  (R.τ ⁻¹' G.cut z.1).indicator (fun q =>
    Complex.I * Connection.D A (R.C.e a) ((G.phase z.1).u z.2) q *
      Q.profile.fibre z ((G.phase z.1).u z.2 q)) p

def classes (a : Slot) (K : Set R.M) (z : G.Γ × Sphere) : Lp ℂ 2 (R.dV.restrict K) :=
  Fourier.ProductL2.slice (R.dV.restrict K) (Function.uncurry (Q.field a)) z

def realPart (a : Slot) (K : Set R.M) : Lp ℝ 2 (R.dV.restrict K) :=
  (Complex.reCLM.compLpL 2 (R.dV.restrict K))
    (∫ γ, ∫ θ, Q.classes a K (γ,θ) ∂σ ∂G.ν)

structure Represents (φ : R.M → ℝ) : Prop where
  smooth : SmoothScalar A φ
  local_mem : ∀ a K, IsCompact K → ∀ᵐ z ∂G.ν.prod σ, MemLp (Q.field a z) 2 (R.dV.restrict K)
  integrable : ∀ a K, IsCompact K → Integrable (Q.classes a K) (G.ν.prod σ)
  identity : ∀ a K, IsCompact K →
    Connection.D A (R.C.e a) φ =ᵐ[R.dV.restrict K] ⇑(Q.realPart a K)

end UnitCoefficient

structure SignedAtoms (H : ℝ) where
  coeff : Spatial → Slot → Slot → UnitCoefficient G
  represents : ∀ i j k, (coeff i j k).Represents (fun p => R.potential.B i p j k)
  budget : (∑ i, ∑ j, ∑ k, (coeff i j k).c.budget) ≤ ENNReal.ofReal H

end Curvature.Registration
