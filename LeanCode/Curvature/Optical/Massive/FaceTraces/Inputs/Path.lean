import Curvature.Optical.Massive.FaceTraces.Data

/-!
# Literal paths and Bochner classes on a closed face

Use the same traces at every time, including the caps. The strong
order-one path is selected only almost everywhere. For smooth
covectors the classical slices agree with the traces at every time.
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

open EnergySpace (traceCost)
open Sharp.Euclidean (energy)

variable {s B : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u : ℝ × X → E}

theorem measure (s : ℝ) :
    MeasurePreserving (Subtype.val : Time s → ℝ) (intervalMeasure s) (time s) :=
  measurePreserving_subtype_coe measurableSet_Icc

def cost := 1 + |traceCost|

theorem cost_one : 1 ≤ cost := le_add_of_nonneg_right (abs_nonneg _)

theorem cost_le : traceCost ≤ cost :=
  (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

theorem path (χ : Cutoff) (hs : 0 < s) (d : EnergySpace.Components s u) (hB : 0 ≤ B)
    (he : energy s u ≤ ENNReal.ofReal B) :
    ∃ z : Time s → Hs.realSpace (1/2) 2 E, Continuous z ∧
      ∀ t, Hs.realPhysical Slice.half.1.le (z t) = d.trace t ∧ ‖z t‖ ≤ cost * B := by
  obtain ⟨z,hz,_,hz'⟩ := d.half_trace hs χ
  refine ⟨fun t => z t,hz.restrict,fun t => ?_⟩
  obtain ⟨hv,hn⟩ := hz' t t.property
  have hc := zero_le_one.trans cost_one
  refine ⟨hv,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hB)).mp ?_⟩
  rw [ENNReal.ofReal_mul hc,ofReal_norm]
  exact (le_self_add.trans hn).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal cost_le) he)

theorem section₁ (hs : 0 < s) (d : EnergySpace.Components s u) (he : energy s u ≤ ENNReal.ofReal B) :
    MemLp (fun t : Time s => d.section₁ t) 2 (intervalMeasure s) ∧
    (∀ᵐ t : Time s ∂intervalMeasure s,
      Hs.realPhysical zero_le_one (d.section₁ t) = d.trace t) ∧
    eLpNorm (fun t : Time s => d.section₁ t) 2 (intervalMeasure s) ≤ ENNReal.ofReal B := by
  have hm := d.spatial.mem
  refine ⟨hm.comp_measurePreserving (measure s),?_,?_⟩
  · filter_upwards [(measure s).quasiMeasurePreserving.ae d.spatial.ae,
      (measure s).quasiMeasurePreserving.ae d.value.ae] with t ht ht' using Lp.ext (ht.trans ht'.symm)
  change eLpNorm (d.section₁ ∘ Subtype.val) _ _ ≤ _
  rw [eLpNorm_comp_measurePreserving hm.1 (measure s)]
  exact le_trans (le_trans le_self_add le_self_add) ((d.energy_bounds hs).1.trans he)

theorem covector (χ : Cutoff) (hs : 0 < s) {v : ℝ × X → X} (d : EnergySpace.Components s v)
    (hB : 0 ≤ B) (he : energy s v ≤ ENNReal.ofReal B)
    (hv : ContinuousOn v (Icc 0 s ×ˢ univ))
    (hf : ∀ t : Time s, ContDiff ℝ ∞ (fun x => v (t,x))) :
    ∃ Z : CovectorData s (cost * B), ∀ t, ⇑(value (Z.z t)) =ᵐ[volume] fun x => v (t,x) := by
  obtain ⟨z,hz,hz'⟩ := path χ hs d hB he
  obtain ⟨hm,ha,hb⟩ := section₁ hs d he
  have hh (t : Time s) : ⇑(value (z t)) =ᵐ[volume] fun x => v (t,x) := by
    rw [value,(hz' t).1]
    exact d.value.classical hs hv t.property
  refine ⟨⟨z,hz,fun t => ⟨_,hf t,hh t⟩,fun t => (hz' t).2,fun t => d.section₁ t,hm,?_,
    hb.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hB cost_one))⟩,hh⟩
  exact ha.mono fun t ht => ht.trans (hz' t).1.symm

end Curvature.Optical.Massive.FaceTraces.Inputs
