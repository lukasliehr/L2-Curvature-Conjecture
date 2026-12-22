import Curvature.Initial.LapseCoefficients.Lapse
import Curvature.Initial.LapseBridge.Smooth

/-!
# Pointwise coefficient estimates on a trial prefix

Step 2 of `st:fd069-2:differentiated`. The two time derivatives
are taken on the extended graph. The estimates, including the
inverse comparison of the two tangential gradient norms, hold on
the entire closed trial interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseCoefficients
open Parabolic.Graph (Field Label Ambient Plane Φ X slope speed)
open Continuity (times box gradLength tangentLength thetaExt)
open SpatialBounds (partialLength vLength DqLength thetaSize)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open IncomingMultipliers (State)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open BranchEnergy (spatial)
open NormalLapseEstimate (W)
open LapseBridge (A β ρ a p time)

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "g'" => rotate Q g₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "ω" => W c' g' f' dt'
variable {s : ℝ} (hs : s ∈ times b) (y : Plane)

include H hs

theorem density_bound : ρ H s y ∈ Icc (1/2:ℝ) 4 := by
  rw [ρ,Continuity.rho,Parabolic.Graph.metric,LapseBridge.f,GraphExtension.Phi_at hs.1,
    GraphExtension.slope_at hs.1]
  exact H.measures.rho_bounds (s,y) ⟨hs,trivial⟩

theorem spatial_ρ (i : Fin 2) :
    |spatial i (ρ H s) y| ≤ 4 * (constant * ω (s,y)) := by
  have hp := LapseBridge.ρ_pos H s y
  have hd := ((LapseBridge.slice_smooth H (LapseBridge.smooth_ρ H) (LapseBridge.before H hs)).differentiable (by simp) y).hasFDerivAt
  have he : spatial i (ρ H s) y = ρ H s y * spatial i (fun z => Real.log (ρ H s z)) y := by
    change _ = _ * fderiv ℝ (Real.log ∘ ρ H s) y (axis i)
    rw [((Real.hasDerivAt_log hp.ne').comp_hasFDerivAt y hd).fderiv,smul_apply,smul_eq_mul,
      mul_inv_cancel_left₀ hp.ne']
    rfl
  rw [he,abs_mul,abs_of_pos hp]
  exact mul_le_mul (density_bound H hs y).2 (spatial_log H hs y i) (abs_nonneg _) (by norm_num)

theorem coefficients :
    (∀ i j, |time (A H i j) s y| ≤ constant * ω (s,y)) ∧
    (∀ l i j, |spatial l (A H i j s) y| ≤ constant * ω (s,y)) ∧
    (∀ i, |spatial i (fun z => Real.log (ρ H s z)) y| ≤ constant * ω (s,y)) ∧
    (∀ l i, |spatial l (β H i s) y| ≤ constant * ω (s,y)) ∧
    (∀ i, |spatial i (a H s) y| ≤ constant * ω (s,y)) ∧
    |time (a H) s y| ≤ constant * (ω (s,y) + |p H s y|) :=
  ⟨time_A H hs y,spatial_A H hs y,spatial_log H hs y,spatial_beta H hs y,
    spatial_a_le H hs y,time_a H hs y⟩

end Curvature.Initial.LapseCoefficients
