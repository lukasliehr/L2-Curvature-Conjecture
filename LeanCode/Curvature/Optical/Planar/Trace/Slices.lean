import Curvature.Optical.Hodge.Analysis.Time
import Curvature.Sharp.Euclidean.Derivative
import Curvature.Fourier.ProductL2.Isometry

/-!
# Time representatives of L² lists

For (N3) of `st:planar:norms`, the weak identity in the slab gives
the real test identity in the fixed spatial L² space. Measurable
representatives for the slicing theorem may be replaced by the original
a.e. classes afterwards, including in the increment formula.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Optical.Planar

open Sharp (X time slab openSlab)
open Sobolev (L2Class HasWeakDeriv)
open Fourier.ProductL2 (slice)
open Fourier.TimeSlices (Represents)

variable {T : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {u v : ℝ × X → V}

local instance : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
  (Fourier.separable_euclidean_L2 2 ℝ).1

theorem mem_time_slices (hu : MemLp u 2 (slab T)) :
    MemLp (slice volume u) 2 (time T) ∧
      eLpNorm (slice volume u) 2 (time T) = eLpNorm u 2 (slab T) := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  have he := hu.1.ae_eq_mk
  have hh := Fourier.ProductL2.mem_slice (μ := time T) (ν := volume)
    hu.1.stronglyMeasurable_mk (hu.ae_eq he)
  have he' := Sharp.Euclidean.slice_congr he
  exact ⟨hh.1.ae_eq he'.symm,(eLpNorm_congr_ae he').trans
    (hh.2.trans (eLpNorm_congr_ae he.symm))⟩

theorem weak_slices (hu : MemLp u 2 (slab T)) (hv : MemLp v 2 (slab T))
    (hw : HasWeakDeriv volume (openSlab T) [(1,0)] u v) :
    Fourier.TimeSlices.WeakTime 0 T (slice volume u) (slice volume v) := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  have he := hu.1.ae_eq_mk
  have hd := hv.1.ae_eq_mk
  have hw' := hw.congr (f' := hu.1.mk u) (g' := hv.1.mk v)
    (by rw [← Sharp.slab_open]; exact he) (by rw [← Sharp.slab_open]; exact hd)
  have h₁ : MemLp (hu.1.mk u) 2 ((Fourier.TimeSlices.length 0 T).prod volume) := by
    rw [← Sharp.time_open]
    exact hu.ae_eq he
  have h₂ : MemLp (hv.1.mk v) 2 ((Fourier.TimeSlices.length 0 T).prod volume) := by
    rw [← Sharp.time_open]
    exact hv.ae_eq hd
  have hu' := Sharp.Euclidean.slice_congr he
  have hv' := Sharp.Euclidean.slice_congr hd
  rw [Sharp.time_open] at hu' hv'
  have ht := (Fourier.TimeSlices.weak_time_slices h₁ h₂ hu.1.stronglyMeasurable_mk
    hv.1.stronglyMeasurable_mk).mp hw'
  intro φ
  exact (integral_congr_ae (hu'.mono fun t h => congrArg (deriv φ t • ·) h)).trans
    ((ht φ).trans (congrArg Neg.neg
      (integral_congr_ae (hv'.symm.mono fun t h => congrArg (φ t • ·) h))))

theorem time_representation (hT : 0 < T) (hu : MemLp u 2 (slab T)) (hv : MemLp v 2 (slab T))
    (hw : HasWeakDeriv volume (openSlab T) [(1,0)] u v) :
    ∃ U, Represents 0 T (slice volume u) (slice volume v) U := by
  letI := FiniteDimensional.complete ℝ V
  have h₁ := (mem_time_slices hu).1
  have h₂ := (mem_time_slices hv).1
  rw [Sharp.time_open] at h₁ h₂
  exact Fourier.TimeSlices.representative hT (h₁.integrable (by norm_num))
    (h₂.integrable (by norm_num)) (weak_slices hu hv hw)

theorem timeValue_of_represents {U : ℝ → L2Class 2 V} (hu : MemLp u 2 (slab T))
    (h : Represents 0 T (slice volume u) (slice volume v) U) : Hodge.TimeValue T u U := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  have he : U =ᵐ[time T] slice volume u := by rw [Sharp.time_open]; exact h.ae
  have h₁ := Fourier.ProductL2.represents (μ := time T) (ν := volume) (hu.toLp u)
  have h₂ := Fourier.ProductL2.toSlices_toLp (μ := time T) (ν := volume) hu
  refine ⟨h.continuous,?_⟩
  filter_upwards [he,h₁,h₂,Measure.ae_ae_of_ae_prod hu.coeFn_toLp] with t ht ht' hS ha
  rw [ht,← hS]
  exact ht'.symm.trans ha

end Curvature.Optical.Planar
