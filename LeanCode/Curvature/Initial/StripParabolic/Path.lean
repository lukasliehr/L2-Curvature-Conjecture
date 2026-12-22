import Curvature.Initial.StripParabolic.Energy
import Curvature.Initial.MeasurableScale

/-!
# Realization of the closed-interval norms

For `st:fd062-2:parabolic`, order three suffices as the common
integer space. Its time derivative is the actual within-interval
jet. The trace below is an ordinary supremum over all graph times.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open BranchEnergy (Path down)
open PlanarHeat (I l2 measure)
open MeasurableScale (Data jet complexModel)
open PlanarMultipliers (represents)

abbrev slab (p : Label → ℂ) (s : ℝ) : Scalar := fun y => p (s,y)
def level (b : ℝ) (p : Label → ℂ) (s : ℝ) := size b (slab p s)
def mixed (r b : ℝ) (p : Label → ℂ) := eLpNorm (level b p) 2 (measure r)
def top (r b : ℝ) (p : Label → ℂ) := ⨆ s ∈ times r, level b p s

variable {r b t : ℝ} {p : Label → ℂ} (h : Data r p)

def path : Path r where
  val := (complexModel 3).path h []
  dt := (complexModel 3).path h [none]
  cont := (complexModel 3).continuous h []
  jet := (complexModel 3).continuous h [none]
  has _ ht := (complexModel 3).derivative h [] ht

theorem path_rep (ht : t ∈ times r) : Represents (slab p t) ((path h).val t) :=
  represents (by norm_num) ((complexModel 3).represents h [] ht)

theorem path_dt (ht : t ∈ times r) :
    Represents (slab (jet r p [none]) t) ((path h).dt t) :=
  represents (by norm_num) ((complexModel 3).represents h [none] ht)

theorem path_zero (hz : ∀ y, p (-2,y) = 0) : (path h).val (-2) = 0 :=
  BranchEnergy.rep_zero (path_rep h (left_mem_Icc.mpr h.lower.le)) hz

theorem value (hb : b ≤ 3) (ht : t ∈ times r) :
    level b p t = ‖(down b hb ∘ (path h).val) t‖ₑ :=
  ((path_rep h ht).lower hb).size_eq

include h in
theorem level_cont (hb : b ≤ 3) : ContinuousOn (level b p) (times r) :=
  ((path h).low_cont b hb).enorm.congr (fun _ ht => value h hb ht)

theorem mixed_eq (hb : b ≤ 3) :
    mixed r b p = ENNReal.ofReal ((path h).bulk b hb) := by
  have he : level b p =ᵐ[measure r] fun s => ‖(down b hb ∘ (path h).val) s‖ₑ :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ ht => value h hb ht
  rw [mixed,eLpNorm_congr_ae he,eLpNorm_enorm,Path.bulk,l2,
    ENNReal.ofReal_toReal (PlanarHeat.mem ((path h).low_cont b hb)).2.ne]

theorem top_le (hb : b ≤ 3) :
    top r b p ≤ ENNReal.ofReal ((path h).top b hb) := by
  refine iSup_le fun t => iSup_le fun ht => ?_
  rw [value h hb ht,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((path h).le_top b hb ht)

theorem mixed_congr {q : Label → ℂ} (he : EqOn p q (box r)) :
    mixed r b p = mixed r b q := by
  refine eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_)
  exact congrArg (size b) (funext fun y => he (show (s,y) ∈ box r from ⟨hs,trivial⟩))

theorem top_congr {q : Label → ℂ} (he : EqOn p q (box r)) :
    top r b p = top r b q :=
  iSup_congr fun s => iSup_congr fun hs =>
    congrArg (size b) (funext fun y => he (show (s,y) ∈ box r from ⟨hs,trivial⟩))

end Curvature.Initial.StripParabolic
