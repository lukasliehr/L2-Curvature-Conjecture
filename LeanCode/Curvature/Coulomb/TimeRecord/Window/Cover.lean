import Curvature.Coulomb.TimeRecord.Window.Prefix
import Curvature.LowReference.Global
import Curvature.Terminal.FrameCover.Restriction
import Curvature.Terminal.TemporalInput

/-!
# Gluing over the intervals of a framed cover

For `st:a20-reference-buffer:qualitative`. The intervals of a framed cover form a finite closed
cover of `[0,S]`, and every time has a relative neighbourhood in one of them. Hence a path which is
continuous in `L^p` on every interval is continuous on `[0,S]`. The slab metrics used on an interval
by the cover, by the coefficient paths and by the temporal input coincide.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint ChartSmooth)
open Coulomb.Window (LpPath lpPath_iff)
open Harmonic (X)
open LowReference (ClassB iterate_restrict path_smooth slice_smooth timeDerivative)
open Optical.Lapse (Framed)
open Terminal (FramedCover SixClass narrow)

/-- Continuity in `L^p` is local in time. -/
theorem lpPath_glue {α V ι : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup V]
    [MeasurableSpace V] {I : Set ℝ} {J : ι → Set ℝ} {p : ℝ≥0∞} {v : ℝ → α → V}
    (hJ : ∀ t ∈ I, ∃ j, J j ∈ 𝓝[I] t) (h : ∀ j, LpPath (J j) p μ v) : LpPath I p μ v := by
  refine ⟨fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩ <;> obtain ⟨j,hj⟩ := hJ t ht <;>
    have hm := mem_of_mem_nhdsWithin ht hj
  · exact (h j).borel t hm
  · exact (h j).finite t hm
  · exact ((h j).continuous t hm).mono_left (nhdsWithin_le_iff.mpr hj)

variable {S : ℝ} {B : Framed S}

/-- The intervals of a framed cover are a finite closed cover of `[0,S]`. -/
theorem cover_times (h : FramedCover B) : LowReference.Cover 0 S h.left h.right where
  pos := B.length
  lt j := (h.interval j).lt
  cover := subset_antisymm (iUnion_subset fun j => (h.interval j).subset) fun t ht => by
    obtain ⟨j,hj⟩ := h.cover t ht
    exact mem_iUnion.mpr ⟨j,mem_of_mem_nhdsWithin ht hj⟩

/-- The three restrictions of the slab metric to an interval are the same. -/
theorem window_eq {a b : ℝ} (hab : a < b) (hs : Icc a b ⊆ Icc 0 S) :
    Terminal.window B hab hs = LowReference.restrict B hab hs ∧
      Terminal.window B hab hs = narrow B.slabMetric hab hs := ⟨rfl,rfl⟩

section Six

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {f : ChartPoint → V}

/-- The slices of a field of `SixClass` are a continuous path in `L⁶(dx)`. -/
theorem six_path {a b : ℝ} (hab : a < b) (hf : SixClass a b f) :
    LpPath (Icc a b) 6 volume fun t (x : X) => f (t,x) := by
  haveI : SecondCountableTopology V := secondCountable_of_proper
  obtain ⟨F,hF,he⟩ := hf.six
  exact (lpPath_iff fun t ht =>
    (slice_smooth hf.bounded.smooth ht).continuous.measurable).mpr
      ⟨F,he,((path_smooth hab).mp hF).continuousOn⟩

/-- Fields which are of `SixClass` on every interval of a framed cover: the class `ClassB` on
`[0,S]`, and the paths in `L⁶(dx)` of the values and of the classical time derivative. -/
theorem six_glue (h : FramedCover B) (hf : ChartSmooth (LowReference.window 0 S) f)
    (hc : ∀ j, SixClass (h.left j) (h.right j) f) :
    ClassB 0 S f ∧ LpPath (Icc 0 S) 6 volume (fun t (x : X) => f (t,x)) ∧
      LpPath (Icc 0 S) 6 volume fun t (x : X) => timeDerivative 0 S f (t,x) := by
  have hl (j) := (h.interval j).lt
  refine ⟨ClassB.glue (cover_times h) hf fun j => (hc j).toClassB,
    lpPath_glue h.cover fun j => six_path (hl j) (hc j),lpPath_glue h.cover fun j => ?_⟩
  refine lpPath_congr (six_path (hl j) ((hc j).time (hl j))) fun t ht => funext fun x => ?_
  exact iterate_restrict B.length (hl j) (h.interval j).subset hf 1 ⟨ht,mem_univ x⟩

end Six

end Curvature.Coulomb.TimeRecord
