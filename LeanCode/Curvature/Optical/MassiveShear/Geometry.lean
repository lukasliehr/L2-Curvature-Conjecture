import Curvature.Exterior.RoundJets.Slice
import Curvature.Optical.AngularGeometry.Contractions
import Curvature.Optical.MassiveShear.Closed
import Curvature.Optical.NormalData.Phase
import Curvature.Optical.PhaseSlab.Basic

/-!
# The product and the optical coordinates of the prepared family

For `st:a19-massive-shear:setting`. The product is `[0,S] × ℝ³` with an increasing-time phase on
all of `𝕊²`. The optical coordinates at a time and an angle are the level `u` and the angular
differential `d_ω u`, whose components `y°` in a round orthonormal frame identify the target with
`ℝ × ℝ²`. The exterior bounds use the Cartesian derivatives and the round connection on the
angular slots, on dyadic annuli.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry
open Angular (Sphere Space ChartPlane planeAt)
open Exterior.RoundJets (mixed length)
open Initial.CapArea (Frame)
open NormalData (Ψ)
open PhaseSlab (OpticalSlab)
open Sobolev (MultiIndex)

/-- A smooth oriented maximal vacuum normal product on `[0,S] × ℝ³` with a phase `u` on all
angles of `𝕊²` with `Tu = |∇u| > 0`. Smoothness is up to the caps by local extension. -/
structure Geometry (S : ℝ) extends OpticalSlab S Space where
  le_one : S ≤ 1
  o : slab.Oriented
  vacuum : slab.Vacuum
  maximal : slab.Maximal

namespace Geometry

variable {S : ℝ} (G : Geometry S)

include G in
theorem time : S ∈ Ioc (0:ℝ) 1 := ⟨G.pos,G.le_one⟩

/-- The signed optical data `U = -u(·,·,ω)` on the closed slab. -/
def closed (θ : Sphere) : ClosedData 0 S Space Space :=
  G.phase.closed (mem_univ θ) G.pos rfl G.vacuum G.maximal

/-- The orientation of the slab on the signed data. -/
def orientation (θ : Sphere) : (G.closed θ).Oriented :=
  G.phase.closedOrientation (mem_univ θ) G.pos rfl G.vacuum G.maximal G.o

/-- At each time and angle the optical coordinates `x ↦ (u,d_ω u)` are a smooth diffeomorphism
onto `ℝ × T*_ω𝕊²`, whose Euclidean differential and inverse differential are bounded by one finite
constant. Components in a round orthonormal frame give the coordinates `(u,y°)` in `ℝ × ℝ²`. -/
structure Coordinates : Prop where
  diffeo : ∀ t ∈ Icc 0 S, ∀ θ, ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ, ∀ x, e x = Ψ G.phase.u t θ x
  bounds : ∃ Λ : ℝ, ∀ t ∈ Icc 0 S, ∀ θ x v,
    ‖fderiv ℝ (Ψ G.phase.u t θ) x v‖ ≤ Λ * ‖v‖ ∧ ‖v‖ ≤ Λ * ‖fderiv ℝ (Ψ G.phase.u t θ) x v‖

/-- The slice metric as a field of forms on `ℝ³`. -/
def metric (t : ℝ) (x : Space) : Chart.Form Space := G.slab.slice (t,x)

/-- The phase error `u - t - x·ω`. -/
def error (t : ℝ) (z : Space × Sphere) : ℝ := G.phase.u (t,z.1,z.2) - t - ⟪z.1,(z.2 : Space)⟫

/-- The qualitative bounds on the annuli `R ≤ |x| ≤ 2R` for all large dyadic `R`, with constants
independent of `R`, the time and the angle, at every order. -/
structure Exterior : Prop where
  metric : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ i : ℕ in atTop, ∀ t ∈ Icc 0 S, ∀ x : Space,
    2^i ≤ ‖x‖ → ‖x‖ ≤ 2*2^i →
      ‖iteratedFDeriv ℝ j (fun y => G.metric t y - innerForm Space) x‖ +
        2^i * ‖iteratedFDeriv ℝ j (fun y => G.slab.k (t,y)) x‖ ≤ C * ((2:ℝ)^i)^(-(1/2:ℝ) - j)
  phase : ∀ (γ : MultiIndex 3) (l : ℕ), ∃ C : ℝ, ∀ᶠ i : ℕ in atTop, ∀ t ∈ Icc 0 S, ∀ x : Space,
    2^i ≤ ‖x‖ → ‖x‖ ≤ 2*2^i → ∀ θ, ∀ b : Frame θ,
      length b (mixed (G.error t) γ l x θ) ≤ C * ((2:ℝ)^i)^(-(1/2:ℝ) - (∑ m, γ m : ℕ))

end Geometry
end Curvature.Optical.MassiveShear
