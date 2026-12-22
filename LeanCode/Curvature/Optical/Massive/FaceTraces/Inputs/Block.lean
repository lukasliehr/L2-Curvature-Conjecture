import Curvature.Optical.Massive.FaceTraces.Inputs.Path
import Curvature.Optical.Massive.FaceTraces.Inputs.One
import Curvature.Optical.Massive.FaceTraces.Half

/-!
# Complex block data from a finite component energy

The value used by the corrected shift is the literal closed-interval
trace. The multiplier needs half-order control at every time. The
integrated estimate instead uses the isometric order-one conversion.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.FaceTraces.Inputs

open Sharp (X Cutoff time slab)
open Sobolev (L2Class Hs Gradient)
open Heat.Parameter (Time)
open Hodge (intervalMeasure)
attribute [local instance] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

open Sharp.Euclidean (energy)

variable {s B : ℝ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace W] {u : ℝ × X → W}

theorem block (χ : Cutoff) (hs : 0 < s) (d : EnergySpace.Components s u)
    (hB : 0 ≤ B) (he : energy s u ≤ ENNReal.ofReal B) :
    ∃ U : Data s W (20 * (cost * B)), (∀ t, U.p t = d.trace t) ∧
      ∀ t, U.one t = one (d.section₁ t) := by
  obtain ⟨z,_,hz⟩ := path χ hs d hB he
  obtain ⟨hm,ha,hb⟩ := section₁ hs d he
  let v : Time s → Hs 1 2 W := fun t => one (d.section₁ t)
  have heq : eLpNorm v 2 (intervalMeasure s) =
      eLpNorm (fun t : Time s => d.section₁ t) 2 (intervalMeasure s) :=
    eLpNorm_congr_norm_ae (.of_forall fun _ => one.norm_map _)
  have hv : MemLp v 2 (intervalMeasure s) :=
    ⟨one.continuous.comp_aestronglyMeasurable hm.1,heq.trans_lt hm.2⟩
  have hc := zero_le_one.trans cost_one
  have h₁ : B ≤ 20 * (cost * B) := (le_mul_of_one_le_left hB cost_one).trans
    (le_mul_of_one_le_left (mul_nonneg hc hB) (by norm_num))
  refine ⟨⟨fun t => d.trace t,d.value.continuous.restrict,fun t => ?_,v,hv,?_,
    heq.trans_le (hb.trans (ENNReal.ofReal_le_ofReal h₁))⟩,fun _ => rfl,fun _ => rfl⟩
  · exact complex_half χ ⟨Slice.half.1.le,z t,(hz t).2,
      Filter.EventuallyEq.of_eq (congrArg (fun w : H W => ⇑w) (hz t).1)⟩
  exact ha.mono fun t ht => (one_physical (d.section₁ t)).trans ht

end Curvature.Optical.Massive.FaceTraces.Inputs
