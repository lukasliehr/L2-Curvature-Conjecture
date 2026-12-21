import Curvature.Registration.TiltedK.Derivative
import Curvature.Registration.TiltedK.Column

/-!
# The derivative in reference time coordinates

For `st:fd034-2:tilted-k`, an interior point of the time interval
is interior to the coordinate side. The ordinary derivative of the
inverse parametrization on its time axis is the lapse times the normal.
Continuity suffices at the two ends of the interval.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace Curvature.Registration.CapReference

open Harmonic (X volumeMeasure)
open Temporal (Leaf)
open Scalar (Target)
open Sobolev (axis)
open TiltedK (times)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ)

def chartQ (z : ℝ × X) := R.q (R.y.invFun (Einstein.spacetime z))
def chartW (z : ℝ × X) := R.w (R.y.invFun (Einstein.spacetime z))

theorem terminal_box (hs : p.σ = -1) :
    MapsTo Einstein.spacetime (times ×ˢ closedBall (0:X) p.R) p.Q := by
  intro z hz
  apply p.Q₁_subset hs
  rw [Einstein.spacetime_apply]
  exact CapParameters.mem_box.mpr ⟨hz.1,(mem_closedBall_zero_iff.mp hz.2).trans p.R_lt.le⟩

theorem chart_continuous (hs : p.σ = -1) :
    ContinuousOn R.chartQ (times ×ˢ closedBall (0:X) p.R) ∧
    ContinuousOn R.chartW (times ×ˢ closedBall (0:X) p.R) := by
  have hc := R.inverse_smooth.continuousOn.comp Einstein.spacetime.continuous.continuousOn
    (fun z hz => R.contains (terminal_box hs hz))
  exact ⟨R.q_continuous.comp_continuousOn hc,R.w_continuous.comp_continuousOn hc⟩

theorem chart_derivative (hs : p.σ = -1) (x : X) (hx : x ∈ ball (0:X) p.R)
    (t : ℝ) (ht : t ∈ Ioo (-(1/2):ℝ) 0) :
    ∃ d : ℝ, HasDerivAt (fun s => R.chartQ (s,x)^4) d t ∧
      |d| ≤ 4 * R.chartQ (t,x)^3 * R.chartW (t,x) := by
  let z := Einstein.point t x
  have hx' : (t,x) ∈ times ×ˢ closedBall (0:X) p.R := ⟨Ioo_subset_Icc_self ht,ball_subset_closedBall hx⟩
  have hz : z ∈ p.Q := terminal_box hs hx'
  have hn : R.y.target ∈ 𝓝 z := by
    obtain ⟨U,hu,hU⟩ := R.target_relative
    have hh := R.contains hz
    rw [hU] at hh ⊢
    rw [p.side_terminal hs]
    have hc : Continuous (fun w : Target => w 0) := (EuclideanSpace.proj _).continuous
    exact inter_mem (hu.mem_nhds hh.1)
      ((hc.continuousAt.eventually (gt_mem_nhds (show z 0 < 0 by simpa [z] using ht.2))).mono
        fun _ h => le_of_lt h)
  have hy := (R.inverse_smooth.contMDiffAt hn).mdifferentiableAt (by simp)
  have htcol := R.time_column z hz
  rw [capParamD,mfderivWithin_of_mem_nhds hn] at htcol
  obtain ⟨hq,hb⟩ := R.q_four_derivative (R.y.invFun z)
  have hd := mfderiv_comp z hq hy
  rw [mfderiv_eq_fderiv] at hd
  have hD := (mdifferentiableAt_iff_differentiableAt.mp (hq.comp z hy)).hasFDerivAt
  have hline : HasDerivAt (fun s => Einstein.point s x) (axis 0) t := by
    rw [← Einstein.spacetime_time]
    exact Einstein.spacetime.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hcomp := hD.comp_hasDerivAt t hline
  refine ⟨_,hcomp,?_⟩
  exact (congrArg (fun y : ℝ => |y|) ((DFunLike.congr_fun hd (axis 0)).trans
    (congrArg (mvfderiv I (fun y => R.q y ^ 4) (R.y.invFun z)) htcol))).le.trans hb

end Curvature.Registration.CapReference
