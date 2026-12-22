import Curvature.Optical.Massive.EnergySpace.Leaf

/-!
# The derivative slot in the orthonormal frame

The input derivative arrays for `st:fm110-2:energy-space`
use coordinate directions. Their geometric size is taken after
evaluation on the actual two orthonormal directions.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real ContDiff
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Sharp (X time slab openSlab)
open Sharp.Frame (Leaf ListSpace Word)
open Sobolev (L2Class Hs Gradient axis)
open Heat.Parameter (Time)

variable {s C₀ h η : ℝ} (F : Family C₀ h η s) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def eval (w : Gradient 2 V) : X →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun v := ∑ i, v i • w i
    map_add' v u := by simp [add_smul,Finset.sum_add_distrib]
    map_smul' c v := by simp [mul_smul] }

theorem eval_axis (w : Gradient 2 V) (i : Fin 2) : eval w (axis i) = w i := by
  change (∑ j, axis i j • w j) = _
  simp [axis]

theorem eval_le (w : Gradient 2 V) (v : X) : ‖eval w v‖^2 ≤ ‖v‖^2 * ‖w‖^2 := by
  change ‖∑ j, v j • w j‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

def frame (w : Base → Gradient 2 V) (z : Base) : Gradient 2 V :=
  WithLp.toLp 2 fun i => eval (w z) (F.e z.1 z.2 i)

omit [InnerProductSpace ℝ V] in
private theorem pair {w v : Gradient 2 V} (h : ∀ i, ‖w i‖^2 ≤ 2 * ‖v‖^2) :
    ‖w‖ ≤ 2 * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq,Fin.sum_univ_two]
  exact (add_le_add (h 0) (h 1)).trans_eq (by ring)

theorem frame_compare (w : Base → Gradient 2 V) (z : Base) (hz : z ∈ Strip s) :
    ‖frame F w z‖ ≤ 2 * ‖w z‖ ∧ ‖w z‖ ≤ 2 * ‖frame F w z‖ := by
  let t : Time s := ⟨z.1,hz.1⟩
  let D := F.slice t
  have he : F.e z.1 = D.e := F.e_eq t
  have hf (i) : frame F w z i = eval (w z) (D.e z.2 i) := by
    change eval (w z) (F.e z.1 z.2 i) = _
    rw [he]
  refine ⟨pair fun i => ?_,pair fun i => ?_⟩
  · rw [hf]
    exact (eval_le _ _).trans (mul_le_mul_of_nonneg_right (D.frame_column _ _) (sq_nonneg _))
  have h (u : X) : ‖eval (w z) u‖^2 ≤ D.g z.2 u u * ‖frame F w z‖^2 := by
    rw [show D.g z.2 u u = ∑ i, ((D.e z.2).repr u i)^2 from (D.orthogonal z.2).squared u,Sobolev.gradient_norm_sq]
    conv_lhs => rw [← (D.e z.2).sum_repr u,map_sum]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [map_smul,norm_smul,Real.norm_eq_abs,← hf]
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => |(D.e z.2).repr u j|) (fun j => ‖frame F w z j‖)
  have hh := h (axis i)
  rw [eval_axis] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by
    simpa only [Sobolev.norm_axis,one_pow,mul_one] using (D.bounds_two z.2 (axis i)).2)
    (sq_nonneg _))

theorem frame_size (w : Base → Gradient 2 V) :
    eLpNorm (frame F w) 2 (slab s) ≤ 2 * eLpNorm w 2 (slab s) ∧
    eLpNorm w 2 (slab s) ≤ 2 * eLpNorm (frame F w) 2 (slab s) := by
  have he : ∀ᵐ z ∂slab s, z ∈ Strip s :=
    (Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ t ∂time s, t ∈ Icc 0 s from ae_restrict_mem measurableSet_Icc)).mono
      fun _ hz => ⟨hz,mem_univ _⟩
  have h₁ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (he.mono fun z hz => (frame_compare F w z hz).1) 2
  have h₂ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (he.mono fun z hz => (frame_compare F w z hz).2) 2
  simpa only [ENNReal.ofReal_ofNat] using And.intro h₁ h₂

end Curvature.Optical.Massive.EnergySpace
