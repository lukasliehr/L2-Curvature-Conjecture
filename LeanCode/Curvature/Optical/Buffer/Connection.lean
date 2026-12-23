import Curvature.Optical.AngularGeometry.Cuts
import Curvature.Optical.AngularGeometry.MixedNorms
import Curvature.Optical.Buffer.Frame
import Curvature.Optical.Buffer.Profiles
import Curvature.Optical.Buffer.SliceTrace

/-!
# Localized traces of the connection coefficients

For `st:fd093-1:connection`. The spatial array 𝒜 has slice norms at most `Cη`, so the transverse
trace inequality applies to it. The array `𝒜₀` is only bounded in `L⁴`, and it is multiplied by the
cutoff `χ_{r,r+1}`. Hölder on the ball of radius `r+1` bounds the product and its derivative in
`L²`. Integration over `[0,S]` with `S ≤ 1` gives the bulk bounds.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (sliceVolume sectionArea face)

/-- The square root of the transverse trace inequality. -/
theorem trace_root {A : ℝ} (hA : 0 ≤ A) {I x y z : ℝ≥0∞}
    (h : I ≤ 2 * ENNReal.ofReal (A^2) ^ 3 * x * y) (hx : x ≤ z) (hy : y ≤ z) :
    I ^ (1/2:ℝ) ≤ ENNReal.ofReal (2*A^3) * z := by
  have h1 : I ≤ (ENNReal.ofReal (2*A^3) * z) ^ (2:ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.ofReal_rpow_of_nonneg
      (by positivity) (by norm_num),Real.rpow_two,ENNReal.rpow_two]
    refine h.trans ?_
    rw [mul_assoc,sq z]
    refine mul_le_mul' ?_ (mul_le_mul' hx hy)
    rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [pow_nonneg hA 6]
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_mul]
  norm_num

section Arrays

variable {S Λ : ℝ} {hS : 0 < S} (B : BufferSlab S Λ) {t : ℝ} {ι : Type*}
    {f : ι → ℝ × Space → ℝ}

/-- An array of functions at one time as a map into a Euclidean space. -/
def arrayAt (f : ι → ℝ × Space → ℝ) (t : ℝ) (x : Space) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => f i (t,x)

theorem arrayAt_norm [Fintype ι] (x : Space) : ‖arrayAt f t x‖ = SliceFrame.size f (t,x) := by
  rw [EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => sq_abs _)

theorem component_pair (ht : t ∈ Icc 0 S) (i : ι) (x w : Space) :
    B.slab.slice (t,x) (B.slab.grad (t,x) (f i)) w = fderiv ℝ (fun x => f i (t,x)) x w := by
  refine (B.slab.grad_pair (p := (t,x)) ht (f i) w).trans ?_
  change (mfderiv 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) (fun x => f i (t,x)) x) w = _
  rw [mfderiv_eq_fderiv]
  rfl

variable (hf : ∀ i, SmoothFunction (Time.Domain.closedInterval hS) Space (f i))
    (ht : t ∈ Icc 0 S)
include hf ht

theorem component_contDiff (i : ι) : ContDiff ℝ ∞ fun x => f i (t,x) :=
  (AngularGeometry.PositivePhase.slice_smooth (hf i) ht).contDiff

theorem arrayAt_contDiff [Fintype ι] : ContDiff ℝ ∞ (arrayAt f t) :=
  contDiff_euclidean.mpr fun i => component_contDiff hf ht i

variable [Fintype ι]

theorem arrayAt_component (i : ι) (x w : Space) :
    fderiv ℝ (arrayAt f t) x w i = fderiv ℝ (fun x => f i (t,x)) x w := by
  have h1 := ((arrayAt_contDiff hf ht).differentiable (by simp) x).hasFDerivAt
  have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h1).fderiv
  exact (DFunLike.congr_fun h2 w).symm

/-- The derivative of an array is bounded by the length of its gradients. -/
theorem arrayAt_fderiv (x w : Space) : ‖fderiv ℝ (arrayAt f t) x w‖ ≤
    √(B.slab.slice (t,x) w w) * SliceFrame.dsize B.slab f (t,x) := by
  have hg := B.slab.riemannian t ht
  have h0 : ∀ v : Space, 0 ≤ B.slab.slice (t,x) v v := fun v =>
    (mul_nonneg (inv_nonneg.mpr B.Λ_pos.le) (sq_nonneg _)).trans (B.lower t ht x v)
  rw [EuclideanSpace.norm_eq,SliceFrame.dsize,← Real.sqrt_mul (h0 w)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs,arrayAt_component hf ht,← component_pair B ht,mul_comm]
  exact LinearMap.BilinForm.apply_sq_le_of_symm (B.slab.slice (t,x)).toBilinForm h0
    ⟨fun v w => hg.symm x v w⟩ _ _

theorem dsize_continuous : Continuous fun x => SliceFrame.dsize B.slab f (t,x) := by
  have h1 : Continuous fun x : Space => B.slab.slice (t,x) :=
    (B.slice_smooth.spatial ht).continuous
  have h2 : Continuous fun x : Space => (B.slab.slice (t,x)).inverse :=
    continuous_iff_continuousAt.mpr fun x =>
      ContinuousAt.comp (g := ContinuousLinearMap.inverse) (f := fun x => B.slab.slice (t,x))
        ((PhaseSlab.slice_invertible (D := B.slab) (p := (t,x)) ht).contDiffAt_map_inverse
          (n := 0)).continuousAt h1.continuousAt
  have h3 (i : ι) : Continuous fun x : Space => B.slab.grad (t,x) (f i) := by
    refine (h2.clm_apply ((component_contDiff hf ht i).continuous_fderiv (by simp))).congr
      fun x => ?_
    refine (PhaseSlab.slice_invertible (D := B.slab) (p := (t,x)) ht).injective ?_
    rw [(PhaseSlab.slice_invertible (D := B.slab) (p := (t,x)) ht).self_apply_inverse]
    exact ContinuousLinearMap.ext fun w => (component_pair B ht i x w).symm
  exact (continuous_finsetSum _ fun i _ => (h1.clm_apply (h3 i)).clm_apply (h3 i)).sqrt

end Arrays
end Curvature.Optical.Buffer
