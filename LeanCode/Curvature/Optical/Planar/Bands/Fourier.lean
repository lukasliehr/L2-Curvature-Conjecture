import Curvature.Optical.Planar.Bands.Time
import Curvature.Sharp.Euclidean.Derivative

/-!
# Fourier lists on the slab

For `st:planar:norms` (N5), use the same zeroed L² slice map even
when no finite time norm has been established. A list in the
distribution space gives precisely the same blocks when the two
realizations overlap.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Planar.Bands

open Sharp (X Cutoff slab time)
open Sobolev (L2Class)
open Fourier.ProductL2 (slice stronglyMeasurable_slice)

variable {E : Type*} [NormedAddCommGroup E] {T : ℝ} (C : Cutoff) (q : ℝ≥0∞)
    {u v : ℝ × X → E}

theorem measurable_slice [SeparableSpace E] (hu : AEStronglyMeasurable u (slab T)) :
    AEStronglyMeasurable (slice volume u) (time T) := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
    (Fourier.separable_euclidean_L2 2 ℝ).1
  exact (stronglyMeasurable_slice volume hu.stronglyMeasurable_mk).aestronglyMeasurable.congr
    (Sharp.Euclidean.slice_congr hu.ae_eq_mk.symm)

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]

def fourier (T : ℝ) (u : ℝ × X → E) :=
  ∑' j, eLpNorm (fun t => Sharp.project C j (slice volume u t)) q (time T)

def fixedFourier (f : L2Class 2 E) := ∑' j, ‖Sharp.project C j f‖ₑ

theorem fixedFourier_eq (f : L2Class 2 E) :
    fixedFourier C f = Sharp.spatialBesov C (Sharp.l2 E f) := by
  simp only [fixedFourier,Sharp.spatialBesov,Sharp.block_l2]

theorem measurable_fourier [SeparableSpace E] (hu : AEStronglyMeasurable u (slab T)) (j : ℕ) :
    AEStronglyMeasurable (fun t => Sharp.project C j (slice volume u t)) (time T) :=
  (Sharp.project C j).continuous.comp_aestronglyMeasurable (measurable_slice hu)

theorem fourier_congr (he : u =ᵐ[slab T] v) :
    fourier C q T u = fourier C q T v :=
  tsum_congr fun j => eLpNorm_congr_ae
    ((Sharp.Euclidean.slice_congr he).mono fun _ h => congrArg (Sharp.project C j) h)

theorem fourier_ae {f : Sharp.D T E}
    (h : ⇑f =ᵐ[time T] fun t => Sharp.l2 E (slice volume u t)) :
    ∀ᵐ t ∂time T, ∀ j, Sharp.block C j (f t) = Sharp.project C j (slice volume u t) := by
  filter_upwards [h] with t ht j
  rw [ht,Sharp.block_l2]

theorem fourier_eq {f : Sharp.D T E}
    (h : ⇑f =ᵐ[time T] fun t => Sharp.l2 E (slice volume u t)) :
    fourier C q T u = Sharp.besov C q 0 1 f := by
  rw [Sharp.besov_zero_one]
  exact tsum_congr fun j => eLpNorm_congr_ae ((fourier_ae C h).mono fun _ hh => (hh j).symm)

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def realFourier (T : ℝ) (u : ℝ × X → E) :=
  ∑' j, eLpNorm (fun t => Sharp.realProject C j (slice volume u t)) q (time T)

def fixedRealFourier (f : L2Class 2 E) := ∑' j, ‖Sharp.realProject C j f‖ₑ

theorem fixedRealFourier_eq (f : L2Class 2 E) :
    fixedRealFourier C f = Sharp.realSpatialBesov C (Sharp.realL2 E f) := by
  simp only [fixedRealFourier,Sharp.realSpatialBesov_eq,Sharp.realBlock_l2]

theorem measurable_realFourier (hu : AEStronglyMeasurable u (slab T)) (j : ℕ) :
    AEStronglyMeasurable (fun t => Sharp.realProject C j (slice volume u t)) (time T) :=
  (Sharp.realProject C j).continuous.comp_aestronglyMeasurable (measurable_slice hu)

theorem realFourier_congr (he : u =ᵐ[slab T] v) :
    realFourier C q T u = realFourier C q T v :=
  tsum_congr fun j => eLpNorm_congr_ae
    ((Sharp.Euclidean.slice_congr he).mono fun _ h => congrArg (Sharp.realProject C j) h)

theorem realFourier_ae {f : Sharp.RealD T E}
    (h : ⇑f =ᵐ[time T] fun t => Sharp.realL2 E (slice volume u t)) :
    ∀ᵐ t ∂time T, ∀ j, Sharp.realBlock C j (f t) = Sharp.realProject C j (slice volume u t) := by
  filter_upwards [h] with t ht j
  rw [ht,Sharp.realBlock_l2]

theorem realFourier_eq {f : Sharp.RealD T E}
    (h : ⇑f =ᵐ[time T] fun t => Sharp.realL2 E (slice volume u t)) :
    realFourier C q T u = Sharp.realBesov C q 0 1 f := by
  simp only [Sharp.realBesov,Sharp.besov_zero_one,Sharp.blockSize_embedD]
  exact tsum_congr fun j => eLpNorm_congr_ae ((realFourier_ae C h).mono fun _ hh => (hh j).symm)

end Real
end Curvature.Optical.Planar.Bands
