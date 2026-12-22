import Curvature.Initial.DiagonalCaps.Density
import Curvature.Initial.DiagonalCaps.Geometry

/-!
# Induced area at finite regularity

The chart-independent measure in Definition 62.7 uses the pullback
metric in all regular graph coordinates. The local formula also
characterizes the measure when the level is empty.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.DiagonalCaps
open Parabolic.Graph (Ambient Plane)
open Double (Phase)
open Sobolev (axis)

variable {M : Double.Metric} {p : Phase M} {s : ℝ}

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false


theorem Patch.cover (p : Phase M) (s : ℝ) :
    ⋃ A : Patch p s, A.weighted.target = univ :=
  iUnion_eq_univ_iff.mpr fun x => Patch.exists_at x

theorem exists_area (p : Phase M) (s : ℝ) :
    ∃! μ : Measure (p.level s), ∀ A : Patch p s, μ.restrict A.image = A.weighted.localMeasure :=
  DensityChart.existsUnique_measure (Patch.cover p s) MeasurableSet.empty
    (fun A => by simp [DensityChart.patch]) Patch.compatible

def levelArea (p : Phase M) (s : ℝ) := (exists_area p s).exists.choose

theorem levelArea_restrict (A : Patch p s) :
    (levelArea p s).restrict A.image = A.weighted.localMeasure :=
  (exists_area p s).exists.choose_spec A

theorem levelArea_chart (A : Patch p s) {V : Set (p.level s)}
    (hV : MeasurableSet V) (hs : V ⊆ A.image) :
    levelArea p s V = ∫⁻ y in (fun x : p.level s => A.coord x.val) '' V,
      ENNReal.ofReal (A.density y) :=
  DensityChart.measure_chart (X := A.weighted) (levelArea_restrict A) hV hs

theorem levelArea_unique (μ : Measure (p.level s))
    (h : ∀ (A : Patch p s) (V : Set (p.level s)), MeasurableSet V → V ⊆ A.image →
      μ V = ∫⁻ y in (fun x : p.level s => A.coord x.val) '' V, ENNReal.ofReal (A.density y)) :
    μ = levelArea p s := by
  apply measure_ext_of_open_cover (fun A : Patch p s => A.image_open) (Patch.cover p s)
  intro A V hV hs
  exact (h A V hV hs).trans (levelArea_chart A hV hs).symm

theorem levelArea_properties (p : Phase M) (s : ℝ) :
    IsLocallyFiniteMeasure (levelArea p s) ∧ SigmaFinite (levelArea p s) := by
  have h := DensityChart.measure_properties (Patch.cover p s) MeasurableSet.empty
    (fun A => by simp [DensityChart.patch]) (μ := levelArea p s) levelArea_restrict
  exact ⟨h.1,h.2.2.1⟩

instance (p : Phase M) (s : ℝ) : IsLocallyFiniteMeasure (levelArea p s) :=
  (levelArea_properties p s).1

instance (p : Phase M) (s : ℝ) : SigmaFinite (levelArea p s) :=
  (levelArea_properties p s).2

theorem levelArea_empty (h : IsEmpty (p.level s)) : levelArea p s = 0 := by
  ext V
  rw [Set.eq_empty_of_isEmpty V, measure_empty, measure_empty]

abbrev Geometry.area (G : Geometry) (w : Angular.Sphere) (s : ℝ) : Measure (G.level w s) :=
  levelArea (G.phase w) s

end Curvature.Initial.DiagonalCaps
