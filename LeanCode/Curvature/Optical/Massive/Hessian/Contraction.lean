import Curvature.Optical.Massive.Hessian.Smooth

/-!
# Contraction of the antisymmetric Hessian

The output has the extra covector first. In that ordered frame
the fixed curvature matrix has rows A₁ S and −A₀ S (indices 0,1).
-/

open Filter MeasureTheory
open scoped ENNReal Real ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Hessian

open Sharp (X)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    (D : Block W)

def C : W →L[ℂ] Block.Extra W :=
  LinearMap.toContinuousLinearMap {
    toFun v := WithLp.toLp 2 fun i => if i = 0 then D.row 1 (D.S v) else -D.row 0 (D.S v)
    map_add' u v := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [map_add,add_comm]
    map_smul' c u := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [map_smul,smul_neg] }

theorem C_zero (v : W) : C D v 0 = D.row 1 (D.S v) := rfl
theorem C_one (v : W) : C D v 1 = -D.row 0 (D.S v) := rfl

theorem C_bound (v : W) :
    ‖C D v‖ ≤ √2 * max ‖D.row 0‖ ‖D.row 1‖ * ‖D.S‖ * ‖v‖ := by
  let B := max ‖D.row 0‖ ‖D.row 1‖
  have hb : 0 ≤ B := (norm_nonneg _).trans (le_max_left _ _)
  have he (i : Fin 2) : ‖D.row i (D.S v)‖ ≤ B * ‖D.S‖ * ‖v‖ := by
    have hr : ‖D.row i‖ ≤ B := by fin_cases i; exact le_max_left _ _; exact le_max_right _ _
    rw [mul_assoc]
    exact ((D.row i).le_of_opNorm_le hr _).trans (mul_le_mul_of_nonneg_left (D.S.le_opNorm v) hb)
  change _ ≤ √2 * B * ‖D.S‖ * ‖v‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq,Fin.sum_univ_two,C_zero,C_one,norm_neg]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (he 1) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (he 0) 2)).trans_eq ?_
  rw [mul_assoc (√2) B, mul_assoc (√2), mul_pow (√2), Real.sq_sqrt (by norm_num)]
  ring

variable (P : Plane) {D} (hd : D.Clifford)
include hd

theorem smooth (x : X) {F : X → W} (hF : ContDiff ℝ ∞ F) :
    D.extra.expr P (D.grad P F) x =
      D.grad P (D.expr P F) x + P.gauss x • C D (F x) := by
  have hc := hd.covariant P (u := D.grad P F) (x := x)
    ((D.grad_smooth P hF).differentiable (by simp) x)
  have he := antisymmetric P D hF x
  apply PiLp.ext
  intro j
  change _ = D.grad P (fun y => D.A (D.grad P F y)) x j + (P.gauss x • C D (F x)) j
  rw [D.extra_expr,hc,D.expand,D.expand,Fin.sum_univ_two,Fin.sum_univ_two,PiLp.smul_apply]
  change D.row 0 (D.extra.grad P (D.grad P F) x 0 j) +
      D.row 1 (D.extra.grad P (D.grad P F) x 1 j) = _
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · rw [C_zero, ← (D.row 1).map_smul_of_tower]
    rw [neg_smul] at he
    rw [sub_eq_iff_eq_add.mp he,map_add,map_neg]
    abel
  rw [C_one, smul_neg, ← (D.row 0).map_smul_of_tower, ← map_neg, ← neg_smul, ← he,map_sub]
  abel

end Curvature.Optical.Massive.Hessian
