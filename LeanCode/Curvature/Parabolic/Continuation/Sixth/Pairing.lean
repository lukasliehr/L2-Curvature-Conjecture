import Curvature.Parabolic.HeatInverse.Model

/-!
# The pairing across three neighbouring orders

For `sc:paracont:continuation`, polarize the first of the two exact
heat identities. Symmetry on the common domain follows by taking
limits of truncated operators. The middle-order convergence then
allows an arbitrary velocity of that order.
-/

open Filter
open scoped RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Parabolic.Continuation.Sixth
open HeatInverse (Model)

variable {X Y Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {i : Y →L[ℝ] X} {j : Z →L[ℝ] Y} {A : Z →L[ℝ] X}
    (M : Model i j A)

include M

theorem symmetric (z w : Z) :
    ⟪i (j z),A w⟫ = ⟪i (j w),A z⟫ := by
  have he (n : ℕ) : ⟪i (j z),M.P n (A w)⟫ = ⟪i (j w),M.P n (A z)⟫ := by
    rw [← M.commute,← M.commute]
    exact M.symmetric n _ _
  exact tendsto_nhds_unique
    (((tendsto_const_nhds (x := i (j z))).inner (𝕜 := ℝ) (M.strong (A w))).congr'
      (.of_forall he)) ((tendsto_const_nhds (x := i (j w))).inner (𝕜 := ℝ) (M.strong (A z)))

theorem polarize (z w : Z) : ⟪j z,j w⟫ = ⟪i (j z) + A z,i (j w)⟫ := by
  have hh (u : Z) : ‖j u‖^2 = ‖i (j u)‖^2 + ⟪i (j u),A u⟫ := M.first u
  have h := hh (z+w)
  rw [map_add,map_add,map_add,norm_add_sq_real,norm_add_sq_real,
    inner_add_left,inner_add_right,inner_add_right,hh z,hh w,symmetric M z w] at h
  rw [inner_add_left,← real_inner_comm (A z)]
  linarith only [h]

theorem pairing (z : Z) (v : Y) : ⟪j z,v⟫ = ⟪i (j z) + A z,i v⟫ := by
  have h := M.middle v
  exact tendsto_nhds_unique
    (((tendsto_const_nhds (x := j z)).inner (𝕜 := ℝ) h).congr'
      (.of_forall fun n => polarize M z (M.L n (i v))))
    ((tendsto_const_nhds (x := i (j z) + A z)).inner (𝕜 := ℝ) ((i.continuous.tendsto v).comp h))

theorem energy (z : Z) (v : Y) :
    ⟪j z,v⟫ + ‖z‖^2 = ⟪i (j z) + A z,i (j z) + (i v + A z)⟫ := by
  rw [pairing M,M.second,← real_inner_self_eq_norm_sq,← inner_add_right]
  congr 1
  abel

omit M in
private theorem scalar {x y c r : ℝ}
    (hy : 0 ≤ y)
    (h : r + y^2 ≤ y * (x + (y/4 + c*(1+x)))) :
    2*r + y^2 ≤ 4*(1+c)^2*(1+x^2) := by
  have h₁ : r + y^2 ≤ y * (y/4 + (1+c)*(1+x)) :=
    h.trans (mul_le_mul_of_nonneg_left (by linarith) hy)
  have h₂ : (1+c)^2 * (1+x)^2 ≤ (1+c)^2 * (2*(1+x^2)) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (1-x)]) (sq_nonneg _)
  nlinarith only [h₁,h₂,sq_nonneg (y/2 - (1+c)*(1+x))]

theorem differential (hi : ∀ y, ‖i y‖ ≤ ‖y‖) (z : Z) (v : Y) {c : ℝ}
    (hf : ‖i v + A z‖ ≤ ‖z‖/4 + c*(1+‖j z‖)) :
    2*⟪j z,v⟫ + ‖z‖^2 ≤ 4*(1+c)^2*(1+‖j z‖^2) := by
  apply scalar (norm_nonneg _)
  rw [energy M]
  refine (real_inner_le_norm ..).trans ?_
  rw [← M.second]
  exact mul_le_mul_of_nonneg_left
    ((norm_add_le ..).trans (add_le_add (hi _) hf)) (norm_nonneg _)

end Curvature.Parabolic.Continuation.Sixth
