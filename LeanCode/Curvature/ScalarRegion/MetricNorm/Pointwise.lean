import Curvature.ScalarRegion.MetricNorm.Basic

/-!
# Comparing the two differential lengths

Lemma 124.3 (`st:fd187-1:metric-norm`). Apply the inverse Gram bound
to each coordinate in an orthonormal basis of the target. Its index
set may be empty. This avoids selecting measurable eigenvectors of a
possibly repeated eigenvalue.
-/

open Filter MeasureTheory Metric Module Set Matrix
open scoped ENNReal ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.ScalarRegion.MetricNorm
open Harmonic (X)
open Sobolev (axis)
open SpatialCap (matrix Comparable)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E)
    {G : Chart.Form X} (F : X →L[ℝ] E)

def component (k : κ) : X :=
  WithLp.toLp 2 (fun i => ⟪b k,F (axis i)⟫)

theorem euclideanSq_sum :
    euclideanSq F = ∑ k, ‖component b F k‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,component]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    (by simpa only [Real.norm_eq_abs,sq_abs] using (b.sum_sq_norm_inner_right (F (axis i))).symm)

theorem lengthSq_sum (G : Chart.Form X) : lengthSq G F =
    ∑ k, (component b F k).ofLp ⬝ᵥ (matrix G)⁻¹ *ᵥ (component b F k).ofLp := by
  simp only [component,WithLp.ofLp_toLp,dotProduct,Matrix.mulVec,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (f := fun k j =>
    ⟪b k,F (axis i)⟫ * ((matrix G)⁻¹ i j * ⟪b k,F (axis j)⟫))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← b.sum_inner_mul_inner,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (F (axis i)),mul_left_comm]

variable [FiniteDimensional ℝ E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hs : ∀ v w, G v w = G w v) (hc : Comparable Λ G)

include hΛ hs hc in
theorem lengthSq_bounds :
    Λ⁻¹ * euclideanSq F ≤ lengthSq G F ∧ lengthSq G F ≤ Λ * euclideanSq F := by
  let e := stdOrthonormalBasis ℝ E
  have hh := (SpatialCap.density_bound hΛ hs hc).2
  rw [lengthSq_sum e F G,euclideanSq_sum e F,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun _ _ => (hh _).1,Finset.sum_le_sum fun _ _ => (hh _).2⟩

include hΛ hs hc in
theorem length_bounds :
    length G F ≤ √Λ * euclideanLength F ∧ euclideanLength F ≤ √Λ * length G F := by
  have hp := zero_lt_one.trans_le hΛ
  obtain ⟨hl,hu⟩ := lengthSq_bounds F hΛ hs hc
  rw [length,euclideanLength,← Real.sqrt_mul hp.le,← Real.sqrt_mul hp.le]
  exact ⟨Real.sqrt_le_sqrt hu,Real.sqrt_le_sqrt ((inv_mul_le_iff₀ hp).mp hl)⟩

include hΛ hs hc in
theorem length_sq : length G F ^ 2 = lengthSq G F :=
  Real.sq_sqrt ((mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hΛ))
    (show 0 ≤ euclideanSq F by unfold euclideanSq; positivity)).trans (lengthSq_bounds F hΛ hs hc).1)

end Curvature.ScalarRegion.MetricNorm
