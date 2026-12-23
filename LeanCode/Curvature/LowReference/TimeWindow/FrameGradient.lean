import Curvature.LowReference.SmoothFields
import Curvature.LowReference.Arrays
import Curvature.Optical.Lapse.Leaf.Slab

/-!
# Frame derivatives and the Cartesian differential

For `st:fd180-3:bulk-terms`. The length of the spatial differential of a scalar in an orthonormal
frame is its length for the inverse metric. So `g ≥ Λ⁻¹` bounds the square sum of the three frame
derivatives of an array by `Λ` times the square of its Cartesian spatial differential.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Bel (ChartPoint ChartSmooth)
open Harmonic (X)
open Optical.Lapse (Framed slab)
open Sobolev (axis)

variable {a Λ : ℝ} (B : Framed a) {z : ChartPoint}

/-- The comparison for one linear form. -/
theorem frame_form (hz : z ∈ slab a) (hΛ : 0 < Λ) (hg : ∀ v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ B.g z v v)
    (L : X →L[ℝ] ℝ) :
    ∑ i : Fin 3, L (B.e i.succ z).2 ^ 2 ≤ Λ * ∑ p : Fin 3, L (axis p) ^ 2 := by
  let b : Fin 3 → ℝ := fun i => L (B.e i.succ z).2
  let v : X := ∑ i, b i • (B.e i.succ z).2
  let s := ∑ i, b i ^ 2
  have h₁ : B.g z v v = s := by
    have ho (i j : Fin 3) : B.g z (B.e i.succ z).2 (B.e j.succ z).2 = if i = j then 1 else 0 :=
      B.spatial_ortho hz i j
    simp only [v,map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,ho]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_two]
  have h₂ : L v = s := by
    simp only [v,map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => (pow_two _).symm
  have h₃ : L v ^ 2 ≤ ‖v‖ ^ 2 * ∑ p : Fin 3, L (axis p) ^ 2 := by
    have he : v = ∑ p, v p • axis p := by
      have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
      simp only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] at h
      exact h.symm
    have hL : L v = ∑ p, v p * L (axis p) := by
      conv_lhs => rw [he]
      simp only [map_sum,map_smul,smul_eq_mul]
    rw [hL,EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h₄ : ‖v‖ ^ 2 ≤ Λ * s := by
    have h := hg v
    rwa [h₁,inv_mul_le_iff₀ hΛ] at h
  have h₀ : 0 ≤ ∑ p : Fin 3, L (axis p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change s ≤ _
  rcases hs.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hΛ.le h₀
  · refine le_of_mul_le_mul_left ?_ h
    calc s * s = L v ^ 2 := by rw [h₂,pow_two]
      _ ≤ Λ * s * ∑ p : Fin 3, L (axis p) ^ 2 := h₃.trans (mul_le_mul_of_nonneg_right h₄ h₀)
      _ = _ := by ring

variable {ι : Type*} [Fintype ι] {W : ι → ChartPoint → ℝ}

/-- The Cartesian differential of an array consists of the differentials of its entries. -/
theorem partial_entry (hW : ∀ k, ContDiffOn ℝ ∞ (W k) (slab a)) (hz : z ∈ slab a) (p : Fin 3)
    (k : ι) : spacePartial p (arrayField W) z k = spacePartial p (W k) z := by
  have hd (k : ι) : DifferentiableAt ℝ (fun x : X => W k (z.1,x)) z.2 :=
    (((hW k).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x _ => ⟨hz.1,mem_univ _⟩).contDiffAt univ_mem).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (fun x : X => arrayField W (z.1,x)) z.2 :=
    differentiableAt_euclidean.mpr hd
  have h := ((EuclideanSpace.proj k : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp z.2
    hf.hasFDerivAt).fderiv
  exact (DFunLike.congr_fun h (axis p)).symm

/-- The square sum of the frame derivatives is at most `Λ` times the square of the Cartesian
differential. -/
theorem frame_gradient_le (hz : z ∈ slab a) (hΛ : 0 < Λ)
    (hg : ∀ v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ B.g z v v) (hW : ∀ k, ContDiffOn ℝ ∞ (W k) (slab a)) :
    ‖arrayField (B.d W) z‖ ^ 2 ≤ Λ * ‖spaceGradient (arrayField W) z‖ ^ 2 := by
  let L (k : ι) : X →L[ℝ] ℝ :=
    (fderivWithin ℝ (W k) (slab a) z).comp (ContinuousLinearMap.inr ℝ ℝ X)
  have h₁ : ‖arrayField (B.d W) z‖ ^ 2 = ∑ k, ∑ i : Fin 3, L k (B.e i.succ z).2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    refine congrArg (· ^ 2) (congrArg (fderivWithin ℝ (W k) (slab a) z) ?_)
    exact B.frame_succ hz i
  have h₂ : ‖spaceGradient (arrayField W) z‖ ^ 2 = ∑ k, ∑ p : Fin 3, L k (axis p) ^ 2 := by
    rw [spaceGradient,Sobolev.gradient_norm_sq,Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine (EuclideanSpace.real_norm_sq_eq _).trans (Finset.sum_congr rfl fun k _ => ?_)
    refine congrArg (· ^ 2) ((partial_entry hW hz p k).trans ?_)
    exact spacePartial_eq ((smooth_iff B.length).mpr (hW k)) hz p
  rw [h₁,h₂,Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => frame_form B hz hΛ hg (L k)

end Curvature.LowReference.TimeWindow
