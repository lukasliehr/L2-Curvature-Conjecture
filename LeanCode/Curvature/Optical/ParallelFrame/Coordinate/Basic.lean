import Curvature.Optical.ParallelFrame.Covariant.Maxima
import Curvature.Optical.ParallelFrame.Covariant.Frame

/-!
# Coordinate arrays on a broad face

For `st:fd096-1:frame-coordinate` the derivative direction is the
first index of each array. The remaining matrix is measured in the
Frobenius norm. The derivatives of the coordinate vector fields use
the actual horizontal tensor norm.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical

open Sharp (X time slab xt)
open Sharp.Frame (basis)
open Sharp.Frame.SlabField (coordinate)
open Heat.Plane (Mat)
open Sobolev (axis)

namespace ParallelFrame

abbrev Array₃ := PiLp 2 (fun _ : Fin 2 => Mat)

theorem triple_entry_le (F : Array₃) (i j k : Fin 2) : |F i j k| ≤ ‖F‖ :=
  (entry_le (F i) j k).trans (PiLp.norm_apply_le F i)

theorem norm_two_le {V : Type*} [NormedAddCommGroup V]
    {F : PiLp 2 (fun _ : Fin 2 => V)} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ‖F i‖ ≤ b) :
    ‖F‖ ≤ 2*b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (h 0) 2,
    pow_le_pow_left₀ (norm_nonneg _) (h 1) 2,sq_nonneg b]

theorem triple_le {F : Array₃} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j k, |F i j k| ≤ b) :
    ‖F‖ ≤ 4*b := by
  exact (norm_two_le (by positivity : 0 ≤ 2*b) (fun i => frobenius_le hb (h i))).trans_eq
    (by ring)

end ParallelFrame

namespace BroadFace

open ParallelFrame (Array₃)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}

def metricGradient (z : ℝ × X) : Array₃ :=
  WithLp.toLp 2 fun i => fderiv ℝ (H.P z.1).matrix z.2 (axis i)

def densityGradient (z : ℝ × X) : X :=
  WithLp.toLp 2 fun i => fderiv ℝ (H.P z.1).ρ z.2 (axis i)

def connectionArray (z : ℝ × X) : Array₃ :=
  WithLp.toLp 2 fun i => Matrix.of fun k j => (H.P z.1).Γ k i j z.2

def coordGradient (i : Fin 2) := H.length (H.gradient (coordinate i))

def coordTime (i : Fin 2) := H.length (H.Dt (coordinate i))

def coordinateSize : ℝ≥0∞ :=
  xt s 2 ⊤ H.metricGradient + xt s 2 ⊤ H.densityGradient + xt s 2 ⊤ H.connectionArray +
    ∑ i, (xt s 2 ⊤ (H.coordGradient i) + xt s 2 ⊤ (H.coordTime i))

def coordinateSup : ℝ≥0∞ := ∑ i, eLpNorm (H.length (coordinate i)) ⊤ (slab s)

def initialScalars : ℝ≥0∞ :=
  ∑ i, ∑ j, eLpNorm (fderiv ℝ (fun x => (H.P 0).g x (basis i) (H.frame 0 x j))) 2 volume

theorem metricGradient_zero (x : X) : H.metricGradient (0,x) = H.initialGradient x := rfl

theorem connectionArray_apply (z : ℝ × X) (i k j : Fin 2) :
    H.connectionArray z i k j = (H.P z.1).Γ k i j z.2 := rfl

theorem connectionArray_on (hz : z ∈ ClosedData.cylinder 0 s X) (i k j : Fin 2) :
    H.connectionArray z i k j =
      (SectionCurl.Commutator.Γ H.γ z (axis i) (axis j)) k := by
  rw [H.connectionArray_apply,Heat.Plane.Comparable.Γ,show (H.P z.1).g =
    SectionCurl.Commutator.slice H.γ z.1 from funext (H.P_g hz.1)]
  rfl

end BroadFace
end Curvature.Optical
