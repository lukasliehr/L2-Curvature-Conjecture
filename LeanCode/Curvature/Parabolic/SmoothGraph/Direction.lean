import Curvature.Parabolic.SmoothGraph.Steps
import Curvature.Parabolic.Pointwise.Constructor

/-!
# Parameter directions commute with time derivatives

Integrate between two arbitrary times first. Differentiate that
equality of parameter maps using bounded evaluation and integration.
The recovered derivative is relative to the closed interval.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.SmoothGraph
open CurveIntegral (extend integralCLM)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℝ} {hT : 0 < T} {P : Set E} {n : ℕ} {U V : E → Curve T F}

def direction (v : E) (U : E → Curve T F) (p : E) := fderiv ℝ U p v

theorem Rate.direction (hu : Rate hT P U V) (ho : IsOpen P)
    (hs : ContDiffOn ℝ ∞ U P) (hs' : ContDiffOn ℝ ∞ V P) (v : E) :
    Rate hT P (direction v U) (direction v V) := by
  intro p hp t
  apply Pointwise.Family.derivative_of_increment (hab := hT)
  intro a b
  have hd := (hs.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp) |>.hasFDerivAt
  have hd' := (hs'.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp) |>.hasFDerivAt
  have h₀ := ((ContinuousMap.evalCLM ℝ b).hasFDerivAt.comp p hd).sub
    ((ContinuousMap.evalCLM ℝ a).hasFDerivAt.comp p hd)
  have h₁ := (integralCLM hT.le a b).hasFDerivAt.comp p hd'
  have he := (ho.eventually_mem hp).mono
    (fun q hq => (CurveIntegral.sub_eq_integral hT.le (hu q hq) a b).symm)
  exact DFunLike.congr_fun ((h₀.congr_of_eventuallyEq he).unique h₁) v

theorem Steps.direction (hu : Steps hT P n U) (ho : IsOpen P) (v : E) :
    Steps hT P n (direction v U) := by
  induction n generalizing U with
  | zero =>
    exact (hu.smooth.fderiv_of_isOpen ho
      (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const
  | succ n ih =>
    rw [Steps]
    obtain ⟨hv,hw⟩ := hu.next
    exact ⟨(hu.smooth.fderiv_of_isOpen ho
      (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const,
      _,hv.direction ho hu.smooth hw.smooth v,ih hw⟩

end Curvature.Parabolic.SmoothGraph
