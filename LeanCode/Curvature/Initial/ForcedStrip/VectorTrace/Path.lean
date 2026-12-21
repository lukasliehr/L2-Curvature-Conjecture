import Curvature.Initial.ForcedStrip.Trace
import Curvature.Initial.ForcedStrip.Measurable
import Curvature.Initial.ForcedStrip.Finiteness
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Strong paths and the graph norm conventions

For Proposition 49.20 (`st:initial-angular:vector-trace-prop`) identify the
actual half-order size of the time derivative, including the derivatives
within the interval at both endpoints. Here the time measure is Lebesgue
measure on the closed interval. Leaf Sobolev sizes use the horizontal
chart with no area factor.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Plane Ambient)
open Continuity (times)
open PlanarHeat (I measure mem l2)
open Sobolev (Hs)
open Sobolev.VectorDistribution (complexInjection_physical L1Loc)
open Norms (Horizontal Represents size timeMeasure timeLp timeSup leafH mixedH)
open Trace (Strong high low middle base)

attribute [local instance 50] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 1536

theorem Norms.represents_of_ae {ρ : ℝ} {u : Horizontal ρ} (hρ : 0 ≤ ρ)
    {f : Plane → ℂ} (he : ⇑(Hs.physical hρ u) =ᵐ[volume] f) : Represents f u := by
  have hi := (Lp.memLp (Hs.physical hρ u)).locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  refine ⟨hi.congr he,?_⟩
  rw [complexInjection_physical hρ]
  exact congrArg L1Loc.injection (L1Loc.ext ((L1Loc.repr_ofFunction ℂ hi).trans
    (he.trans (L1Loc.repr_ofFunction ℂ (hi.congr he)).symm)))

namespace VectorTrace

theorem timeLp_enorm {E : Type*} [NormedAddCommGroup E] {u : ℝ → E}
    {b : ℝ → ℝ≥0∞} (hu : ContinuousOn u (times 2))
    (he : ∀ s ∈ times 2, b s = ‖u s‖ₑ) :
    timeLp 2 b = eLpNorm u 2 timeMeasure := by
  have ha : b =ᵐ[timeMeasure] fun s => ‖u s‖ₑ :=
    (ae_restrict_mem measurableSet_Icc).mono he
  have hm : AEMeasurable b timeMeasure :=
    (mem hu).enorm.1.aemeasurable.congr ha.symm
  rw [timeLp,if_pos hm,eLpNorm_congr_ae ha,eLpNorm_enorm]

variable {F : Phase} {w : Sphere} {φ : Ambient → ℝ} {p : ℝ → Strong}

theorem mixed_eq {ρ : ℝ} (hρ : ρ ≤ 3) (hc : ContinuousOn p (times 2))
    (hr : ∀ s ∈ times 2, Represents (fun y => (F.pullScalar w φ s y : ℂ)) (p s)) :
    mixedH F w 2 ρ φ = eLpNorm (Trace.includeOrder hρ ∘ p) 2 timeMeasure := by
  exact timeLp_enorm ((Trace.includeOrder hρ).continuous.comp_continuousOn hc)
    fun s hs => ((hr s hs).lower hρ).size_eq

private theorem coe_derivative {s : ℝ} (hs : s ∈ times 2) {f : ℝ → ℝ} {z : ℂ}
    (hd : HasDerivWithinAt (fun t => (f t : ℂ)) z (times 2) s) :
    ((derivWithin f (times 2) s : ℝ) : ℂ) = z := by
  have hu := uniqueDiffOn_Icc (by norm_num : (-2:ℝ) < 2) s hs
  have hr : HasDerivWithinAt f z.re (times 2) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s hd
  rw [hr.derivWithin hu]
  exact (hr.ofReal_comp.derivWithin hu).symm.trans (hd.derivWithin hu)

theorem velocity_eq {v : ℝ → Strong} (hc : ContinuousOn v (times 2))
    (hd : ∀ s ∈ times 2, ∀ y, HasDerivWithinAt (fun t => (F.pullScalar w φ t y : ℂ))
      ((v s).representative y) (times 2) s) :
    F.timeHalf w φ = eLpNorm (low ∘ v) 2 timeMeasure := by
  refine timeLp_enorm (low.continuous.comp_continuousOn hc) ?_
  intro s hs
  have he : (fun y => (F.timePartial w φ s y : ℂ)) = (v s).representative :=
    funext fun y => coe_derivative hs (hd s hs y)
  rw [he]
  have hr : Represents (v s).representative (v s) :=
    Norms.represents_of_ae (by norm_num)
      (Hs.representative_ae (by norm_num) _ _).symm
  exact (hr.lower (by norm_num : (1:ℝ)/2 ≤ 3)).size_eq

end VectorTrace
end Curvature.Initial.ForcedStrip
