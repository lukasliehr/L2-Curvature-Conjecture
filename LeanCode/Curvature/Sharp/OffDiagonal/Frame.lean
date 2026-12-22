import Curvature.Sharp.OffDiagonal.Invariant
import Curvature.Sharp.OffDiagonal.Fourier
import Curvature.Sharp.OffDiagonal.Spectral
import Curvature.Sharp.FrameComparison

/-!
# Comparing area and Euclidean blocks in both directions

Use the frame equivalence and its inverse. Each adjoint bound is
the one with the density or reciprocal density weight. All constants
are fixed before choosing the leaf.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real InnerProductSpace
noncomputable section

namespace Curvature.Sharp.OffDiagonal

open Frame (Leaf frameFactor adjointFactor)
open scoped Frame.Leaf
open Heat.Parameter (Lists)
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000

def A (K : ℝ) (r : ℕ) := max 1 (max (frameFactor K r (1/2)) (adjointFactor K r (1/2)))
def C₁ (K : ℝ) (r : ℕ) := D ^ 2 * A K r

theorem one_le_A (K : ℝ) (r : ℕ) : 1 ≤ A K r := le_max_left _ _

theorem one_le_C₁ (K : ℝ) (r : ℕ) : 1 ≤ C₁ K r :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_D) (one_le_A K r)

theorem direct (K : ℝ) (r : ℕ) :
    ENNReal.ofReal (frameFactor K r (1/2)) ≤ ENNReal.ofReal (A K r) :=
  ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))

theorem dual (K : ℝ) (r : ℕ) :
    ENNReal.ofReal (adjointFactor K r (1/2)) ≤ ENNReal.ofReal (A K r) :=
  ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))

variable {K : ℝ} (C : Cutoff) (L : Leaf K) (r : ℕ)

def geometry : Data (L.Pivot r) :=
  (spectral ((L.bundle r).realForm L.P) C).pull (Bands.iso L r)

theorem geometry_size (x : L.Pivot r) :
    (geometry C L r).size x = (L.pair r).size (1/2) x :=
  size_iso (Bands.iso L r) (L.include₁ r) ((L.bundle r).realForm L.P).iota
    (L.include₁_injective r) ((L.bundle r).realForm L.P).iota_injective (L.include₁_apply r) _ _

theorem geometry_band (j : ℕ) (x : L.Pivot r) :
    (geometry C L r).band j x = Bands.spectral L C j x := rfl

theorem half : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num

theorem read (hL : L.density) (x : L.Pivot r) (j : ℕ) :
    Bands.d L C x j ≤ ∑' k, W (C₁ K r) j k * Bands.b L C x k := by
  let U := (L.read r).toContinuousLinearMap
  have hf (v : L.Pivot r) :
      (euclidean C r).size (U v) ≤ ENNReal.ofReal (A K r) * (geometry C L r).size v := by
    rw [geometry_size]
    exact (L.fractional_read r half v).trans (mul_le_mul_left (direct K r) _)
  have ha (v : Lists r) :
      (geometry C L r).size (U.adjoint v) ≤ ENNReal.ofReal (A K r) * (euclidean C r).size v := by
    rw [geometry_size]
    exact (L.fractional_read_adjoint r half hL C v).trans (mul_le_mul_left (dual K r) _)
  exact (geometry C L r).compare (euclidean C r) U (one_le_A K r) hf ha x j

theorem unread (hL : L.density) (x : L.Pivot r) (j : ℕ) :
    Bands.b L C x j ≤ ∑' k, W (C₁ K r) j k * Bands.d L C x k := by
  let U := (L.read r).symm.toContinuousLinearMap
  have hf (v : Lists r) :
      (geometry C L r).size (U v) ≤ ENNReal.ofReal (A K r) * (euclidean C r).size v := by
    rw [geometry_size]
    exact (L.fractional_unread r half v).trans (mul_le_mul_left (direct K r) _)
  have ha (v : L.Pivot r) :
      (euclidean C r).size (U.adjoint v) ≤ ENNReal.ofReal (A K r) * (geometry C L r).size v := by
    rw [geometry_size]
    exact (L.fractional_unread_adjoint r half hL C v).trans (mul_le_mul_left (dual K r) _)
  have h := (euclidean C r).compare (geometry C L r) U (one_le_A K r) hf ha (L.read r x) j
  have he : U (L.read r x) = x := (L.read r).symm_apply_apply _
  rw [he] at h
  exact h

end Curvature.Sharp.OffDiagonal
