import Curvature.Sharp.PlaneAction.Coordinates
import Curvature.Sobolev.RealInteger

/-!
# Real Fourier coordinates and extended Sobolev sizes

Physical real lists use the complexification of their own
orthonormal basis. The extended norm commutes with the finite
sum of squares, without any positive-order membership hypothesis.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal Real SchwartzMap
noncomputable section

namespace Curvature.Sharp.Euclidean

open Sobolev (L2Class Hs Complexified embedL2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

/-- Component in the original real basis, read as a complex scalar. -/
def component (i : ι) (u : L2Class 2 E) : L2Class 2 ℂ :=
  coordinateLp (complexBasis b) i (embedL2 u)

theorem component_ae (i : ι) (u : L2Class 2 E) :
    ⇑(component b i u) =ᵐ[volume] fun x => (b.repr (u x) i : ℂ) := by
  filter_upwards [coordinateLp_apply (complexBasis b) i (embedL2 u), Sobolev.embedL2_ae u]
    with x h₁ h₂
  rw [component,h₁,h₂,complexBasis_repr]

theorem component_fourier (i : ι) (u : L2Class 2 E) :
    (𝓕 (component b i u) : L2Class 2 ℂ) =ᵐ[volume] fun ξ =>
      (complexBasis b).repr ((𝓕 (embedL2 u) : L2Class 2 (Complexified E)) ξ) i := by
  rw [component,coordinate_fourier]
  exact coordinateLp_apply _ _ _

def realSize (s : ℝ) (u : L2Class 2 E) : ℝ≥0∞ :=
  hSize s (𝓕 (embedL2 u) : L2Class 2 (Complexified E))

theorem realSize_sq (s : ℝ) (u : L2Class 2 E) :
    realSize s u ^ 2 = ∑ i, hSize s (𝓕 (component b i u) : L2Class 2 ℂ) ^ 2 := by
  rw [realSize,hSize_sq (complexBasis b) s _ (Lp.aestronglyMeasurable _)]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· ^ 2) (hSize_congr s (component_fourier b i u)).symm

theorem realSize_physical {s : ℝ} (hs : 0 ≤ s) (f : Hs.realSpace s 2 E) :
    realSize s (Hs.realPhysical hs f) = ‖f‖ₑ := by
  rw [realSize,Hs.embedL2_realPhysical,hSize_congr s (Hs.fourier_physical hs f.val),
    hSize_frequency]
  rfl

theorem realNorm_sq {s : ℝ} (f : Hs.realSpace s 2 E) :
    ‖f‖ₑ ^ 2 = ∑ i, hSize s (fun ξ => (complexBasis b).repr (f.val.frequency ξ) i) ^ 2 := by
  rw [← hSize_sq (complexBasis b) s f.val.frequency f.val.measurable_frequency,hSize_frequency]
  rfl

theorem realSize_le {s : ℝ} {u v : L2Class 2 E} {C : ℝ≥0∞}
    (h : ∀ i, hSize s (𝓕 (component b i v) : L2Class 2 ℂ) ≤
      C * hSize s (𝓕 (component b i u) : L2Class 2 ℂ)) :
    realSize s v ≤ C * realSize s u := by
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two,realSize_sq b,mul_pow,realSize_sq b,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left' (h i) 2).trans_eq (mul_pow _ _ 2)

theorem component_smul {u v : L2Class 2 E} {m : X → ℝ}
    (h : ⇑v =ᵐ[volume] fun x => m x • u x) (i : ι) :
    ⇑(component b i v) =ᵐ[volume] fun x => (m x : ℂ) * component b i u x := by
  filter_upwards [component_ae b i v, component_ae b i u, h] with x hv hu hx
  rw [hv,hu,hx,map_smul,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul]

end Curvature.Sharp.Euclidean
