import Curvature.Initial.LapseCoefficients.Time
import Curvature.Initial.LapseRecovery.Pointwise

/-!
# Time variation of the lapse

The vertical graph coordinate is not tangential. Its derivative
therefore retains both the tangential gradient and the normal
component p of the lapse gradient.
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
open Parabolic.Graph (q horizontal)
open Continuity (length)
open LapseBridge (p a time)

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

theorem time_a_eq :
    time (a H) s y = form (g' (Φ f' (s,y))) (Continuity.gradA c' g' f' dt' (s,y))
      (Parabolic.Graph.point 0 (dt' (s,y))) := by
  let L := GraphExtension.lapse (LapseBridge.c H) g' (LapseBridge.f H)
  have hc := (LapseBridge.chart H).open_U.mem_nhds
    (LapseBridge.mem H (LapseBridge.before H hs) y)
  have hd : DifferentiableAt ℝ L (LapseBridge.X H s y) :=
    ((LapseBridge.chart H).smooth_lapse.contDiffAt hc).differentiableAt (by simp)
  have he : (fun t => a H t y) =ᶠ[𝓝 s] fun t => L (LapseBridge.X H t y) := by
    filter_upwards [gt_mem_nhds (LapseBridge.before H hs)] with t ht
    exact ((LapseBridge.chart H).lapse_value
      (show (t,y) ∈ LapseBridge.domain H from ⟨ht,trivial⟩)).symm
  have hh := hd.hasFDerivAt.comp_hasDerivAt s (timePoint H hs y)
  have heq : EqOn (speed (LapseBridge.f H)) dt' (box b) :=
    fun w hw => speed_eq H hw.1 w.2
  have hw : (s,y) ∈ box b := ⟨hs,trivial⟩
  rw [time,he.deriv_eq]
  refine Eq.trans hh.deriv ?_
  rw [LapseBridge.X_eq H hs,Propagation.grad_eq (LapseBridge.chart H) H.prefix H.measures.span
    le_rfl heq hw]
  exact (musical (H.measures.definite _) (fderiv ℝ L (Φ f' (s,y))) _).symm

theorem time_a :
    |time (a H) s y| ≤ constant * (ω (s,y) + |p H s y|) := by
  have hw : (s,y) ∈ box b := ⟨hs,trivial⟩
  have hx : length (g' (Φ f' (s,y))) (Parabolic.Graph.point 0 (dt' (s,y))) ≤ 5 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,(H.measures.bounds _ _).2.trans ?_⟩
    nlinarith [timeLength H hs y,norm_nonneg (Parabolic.Graph.point 0 (dt' (s,y)))]
  have he : gradLength c' g' f' dt' (s,y) ≤ ω (s,y) + |p H s y| := by
    rw [LapseBridge.p_eq H hs]
    exact (LapseRecovery.grad_le H.toNormalizedPrefix hw).trans
      (add_le_add (le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))) le_rfl)
  rw [time_a_eq H hs,mul_comm constant]
  exact (form_le (H.measures.definite _) _ _).trans
    (mul_le_mul he (hx.trans ((by norm_num : (5:ℝ) ≤ 1296).trans large))
      (Real.sqrt_nonneg _) ((show 0 ≤ gradLength c' g' f' dt' (s,y) from Real.sqrt_nonneg _).trans he))

end Curvature.Initial.LapseCoefficients
