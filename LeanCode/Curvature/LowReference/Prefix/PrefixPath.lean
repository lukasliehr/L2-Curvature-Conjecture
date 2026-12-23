import Curvature.LowReference.Calculus
import Curvature.LowReference.ConnectionClasses
import Curvature.LowReference.Prefix.Faces
import Curvature.LowReference.Prefix.Prefix
import Curvature.Strategy.Selected.Exterior

/-!
# The curvature path and the empty cuts of a prefix

Definition `st:fd180-2:prefix`. The original labels of a normal record are data for the qualitative
estimates, so the curvature array in the frame of the record is a continuous path in `L²(dx)` on the
closed time interval. The square sum is over all four ordered slots. An empty or a singleton time
cut of a face has measure zero.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.NormalRecord

open Angular (Space Sphere)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference (JetData arrayField homogeneous_iff)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase.Product (cutClock)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace Record

variable {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- **Definition** `st:fd180-2:prefix`, field 3. The curvature in the frame of the record is a
continuous path in `L²(dx)` on the closed time interval. -/
theorem curvature_continuous :
    ∃ F : ℝ → Lp (EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4 × Fin 4)) 2 (volume : Measure X),
      ContinuousOn F (Icc 0 N.S) ∧
        ∀ t ∈ Icc 0 N.S, F t =ᵐ[volume] fun x => arrayField N.datum.framed.R (t,x) := by
  obtain ⟨w,hw,hv,-⟩ := N.outputs.path
  obtain ⟨u,-,hu⟩ := Strategy.Selected.homogeneous_path N.datum.framed hw hv
  let D : JetData N.S 2 :=
    { toFramed := N.datum.framed
      time := N.length.2
      one := one_le_two
      lapse := fun z hz => (N.lapse hz.1).1 z.2
      comparison := fun z hz v => N.comparable hz.1 z.2 v
      vacuum := N.datum.geometry.vacuum
      maximal := N.datum.geometry.maximal
      coulomb := N.datum.geometry.coulomb
      energy := fun t ht => homogeneous_iff.mpr ⟨u t,hu t ht⟩
      cover := N.datum.collars }
  exact D.connection_classes.2.2.1.continuous N.length.1 2 le_rfl

/-- An empty time cut has zero face measure. -/
theorem cutMeasure_empty {r s : ℝ} (h : s < r) (σ : Sign) (θ : Sphere) (v : ℝ) :
    N.cutMeasure r s σ θ v = 0 := by
  rw [cutMeasure,Icc_eq_empty h.not_ge]
  exact Measure.restrict_empty

end Record

namespace WaveRecord

variable {L : Low p} {w : WaveChoices L} {μ : Multipliers L} {ε : ℝ} {N : Record.{u} μ ε}

/-- **Definition** `st:fd180-2:prefix`. An empty or a singleton time cut has zero face measure. -/
theorem cutMeasure_zero (H : WaveRecord w N) {r s : ℝ} (h : s ≤ r) (σ : Sign) (θ : Sphere)
    (v : ℝ) : N.cutMeasure r s σ θ v = 0 := by
  rcases h.lt_or_eq with h | rfl
  · exact N.cutMeasure_empty h σ θ v
  rw [Record.cutMeasure,Icc_self,(H.measures σ θ v).2]
  exact Measure.restrict_eq_zero.mpr (H.signedFaces.faceMeasure_time σ θ (σ.val * v) s)

end WaveRecord

end Curvature.NormalRecord
