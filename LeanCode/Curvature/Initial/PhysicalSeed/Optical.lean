import Curvature.Initial.Bounds.Geometry
import Curvature.Optical.PreparedInitial
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# From dual-plane charts to coordinate charts and signed Hessian bounds
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalSeed
open Angular (Sphere Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign p q c)
open Optical (Dx Dxx phaseMap PhaseSpace)
open Optical.NormalData (ChartBounds signed signs plus minus column column_apply column_norm)
open RicciCoordinates (form field)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {g h : Field} {u : Seed} {K : ℝ} {w : Sphere} {x : Space}

open Optical.PreparedInitial (Regular Frame chart frameEquiv AffineOutside M₀)

private theorem post {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E ≃ₗ[ℝ] Space) (f : Space → E)
    (hi : (fderiv ℝ f x).IsInvertible) :
    (fderiv ℝ (A ∘ f) x).IsInvertible := by
  let L := A.toContinuousLinearEquiv
  change (fderiv ℝ (L ∘ f) x).IsInvertible
  rw [ContinuousLinearEquiv.comp_fderiv]
  exact ContinuousLinearMap.IsInvertible.comp ⟨L,rfl⟩ hi

theorem coordinates (hc : ChartBounds u K) : Regular u := by
  intro x w
  obtain ⟨e,he,_⟩ := hc w
  let b := (CapArea.frame w).toBasis
  have hh : (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,PhaseSpace w) e x).IsInvertible :=
    ⟨e.mfderivToContinuousLinearEquiv (by simp) x,rfl⟩
  rw [mfderiv_eq_fderiv] at hh
  refine ⟨b,?_⟩
  rw [chart,← he]
  exact post (frameEquiv b) e hh

theorem affine (hu : ∀ x : Space, 3/2 ≤ ‖x‖ → ∀ w : Sphere, u (x,w) = ⟪x,w.val⟫) :
    AffineOutside u (closedBall 0 (3/2)) := by
  intro x hx
  exact hu x (le_of_not_ge (mt mem_closedBall_zero_iff.mpr hx))

theorem prepare (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ u)
    (hu : ∀ x : Space, 3/2 ≤ ‖x‖ → ∀ w : Sphere, u (x,w) = ⟪x,w.val⟫)
    (hc : ChartBounds u K) :
    Optical.PreparedInitial.Bounds u :=
  Optical.PreparedInitial.bounds hs (isCompact_closedBall ..) (affine hu) (coordinates hc)

theorem hessian_minus (u : Seed) (w : Sphere) (x : Space) :
    Dxx (p u minus) w x = - Dxx u (-w) x := by
  have he : Dx (p u minus) w = fun y => -Dx u (-w) y := by
    funext y
    rw [Dx,p,Optical.NormalData.signed_minus]
    exact fderiv_fun_neg
  rw [Dxx,he,fderiv_fun_neg]
  rfl

theorem hessian (h : Optical.PreparedInitial.Bounds u) (σ : Sign) (w : Sphere) (x : Space) :
    ‖Dxx (p u σ) w x‖ ≤ M₀ u := by
  rcases signs σ with rfl|rfl
  · rw [p,Optical.NormalData.signed_plus]
    exact (h.estimates x w).2.2
  rw [hessian_minus]
  refine (norm_neg (Dxx u (-w) x)).trans_le ?_
  exact (h.estimates x (-w)).2.2

/-- Precisely the initial phase fields of the normal-data structure.
The spacetime metric, lapse and their estimates are separate inputs. -/
structure PhaseFields (u : Seed) (K : ℝ) : Prop where
  nonnegative : 0 ≤ K
  smooth : ContMDiff I 𝓘(ℝ,ℝ) ∞ u
  gradient : ∀ w x, ‖Dx u w x‖ ∈ Icc (3/4:ℝ) (5/4)
  hessian : ∀ w x, ‖Dxx u w x‖ ≤ K
  charts : ChartBounds u 2

theorem initial (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ u)
    (hg : ∀ w x, ‖Dx u w x‖ ∈ Icc (3/4:ℝ) (5/4))
    (hc : ChartBounds u 2) (hb : Optical.PreparedInitial.Bounds u) : PhaseFields u (M₀ u) :=
  ⟨hb.nonnegative,hs,hg,fun w x => (hb.estimates x w).2.2,hc⟩

end Curvature.Initial.PhysicalSeed
