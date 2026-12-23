import Curvature.Optical.Alignment.Data
import Curvature.Optical.Alignment.Shear.CutLists

/-!
# Block norms on a set of times

For the last clause of `st:a16-alignment:actual`. On a part J of the time interval each heat block
of the norm `𝒫_q` keeps its slice operator, and only the outer norm in time is restricted to J.
Hence the norm does not increase. It vanishes when J has measure zero, so the leaf norm at the time
itself is used on a singleton.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Heat.Parameter (Time)
open Optical.NormalData (Sign)
open Planar.Bands (Admissible Pq Pq_eq dx outside sample)
open Sharp.Frame (Slab SlabField)
open Sharp.Frame.Slab (field)
open Sharp.HeatComparison (timeNorm)
open Sharp.Interface (dt)
open Strategy.Provisional

variable {T K : ℝ} {a b : ℕ} (p : Profiles) (q : ℝ≥0∞) (A : Slab K T) (J : Set ℝ)
  (F : SlabField a b)

open scoped Classical in
/-- The norm `𝒫_q(F)` on the set J of times. Every heat block has the operator of its slice and the
outer norm is the one of `L^q(J)`. As for the full interval, the norm is infinite when the slices
at almost all times in J are not admissible. -/
def blocksOn : ℝ≥0∞ :=
  if ∀ᵐ t ∂(dt T).restrict {t | t.val ∈ J}, Sharp.Interface.admissible A.leaves (field F) t then
    ∑' j, eLpNorm (α := NullMeasurableSpace (Time T) (dt T))
      (fun t => dx p (A.leaves t) (sample A F t) j) q ((dt T).completion.restrict {t | t.val ∈ J})
  else ⊤

/-- The essential supremum in time, as every outer norm, can only decrease on a part of the
interval. -/
theorem blocksOn_le : blocksOn p q A J F ≤ Pq p q A F := by
  by_cases h : Admissible A F
  · rw [Pq_eq p q A h,blocksOn,if_pos (ae_restrict_of_ae h)]
    exact ENNReal.tsum_le_tsum fun j => eLpNorm_mono_measure _ Measure.restrict_le_self
  · rw [(outside p q A h).1]
    exact le_top

/-- On the whole interval this is the norm `𝒫_q`. -/
theorem blocksOn_full : blocksOn p q A (Icc 0 T) F = Pq p q A F := by
  have h : {t : Time T | t.val ∈ Icc 0 T} = univ := eq_univ_of_forall fun t => t.property
  have h₁ : (dt T).restrict {t | t.val ∈ Icc 0 T} = dt T :=
    (congrArg (dt T).restrict h).trans Measure.restrict_univ
  have h₂ : (dt T).completion.restrict {t | t.val ∈ Icc 0 T} = (dt T).completion :=
    (congrArg (dt T).completion.restrict h).trans Measure.restrict_univ
  unfold blocksOn
  rw [h₁,h₂]
  rfl

/-- On a set of measure zero the norm vanishes, in particular on a singleton. -/
theorem blocksOn_null (h : volume J = 0) : blocksOn p q A J F = 0 := by
  have h₁ : dt T {t | t.val ∈ J} = 0 := by
    rw [dt,(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    exact measure_mono_null (image_subset_iff.mpr fun _ ht => ht) h
  have h₂ : (dt T).restrict {t | t.val ∈ J} = 0 := Measure.restrict_eq_zero.mpr h₁
  have h₃ : (dt T).completion.restrict {t | t.val ∈ J} = 0 :=
    Measure.restrict_eq_zero.mpr ((Measure.completion_apply _ _).trans h₁)
  unfold blocksOn
  rw [h₂,h₃]
  simp

end Curvature.Optical.Alignment
