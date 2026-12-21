import Curvature.Introduction.Propagation.Graph.Coordinates
import Curvature.Geometry.Contraction
import Mathlib.Algebra.Order.Chebyshev

/-!
# Bounding the observer contraction in Cartesian coordinates

In `st:fe001-1:graph-observer`, the inverse of the positive observer
metric has a correction of the same sign as the original correction.
Each slot costs 16 for this inverse and four for the Cartesian sum.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature
open Harmonic (X)
open Registration.Scalar (Target)
open Sobolev (axis)
open Einstein (point)

namespace Propagation

private theorem observer_inverse {B : Chart.Form Target} {T : Target}
    (hi : B.IsInvertible) (hs : ∀ u v, B u v = B v u) (ht : B T T = -1)
    {A : Matrix (Fin 4) (Fin 4) ℝ}
    (ha : ∀ i j, A i j = B (axis i) (axis j) + 2 * B (axis i) T * B (axis j) T) :
    A⁻¹ = Matrix.of fun i j => B.inverse (EuclideanSpace.proj i) j + 2 * T i * T j := by
  let v (i : Fin 4) := B.inverse (EuclideanSpace.proj i) + (2*T i) • T
  let Q := Observer.form B.toBilinForm T
  have hv (i : Fin 4) (u : Target) : Q (v i) u = u i := by
    unfold Q
    rw [Observer.form_apply]
    change B (v i) u + 2 * B (v i) T * B u T = u i
    simp only [v,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hi.self_apply_inverse,
      ht,hs u T]
    change u i + 2 * T i * B T u + 2 * (T i + 2 * T i * -1) * B T u = u i
    ring
  have he (i j : Fin 4) : A i j = Q (axis i) (axis j) :=
    (ha i j).trans (Observer.form_apply B.toBilinForm T _ _).symm
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  change ∑ k, v i k * A k j = _
  calc
    _ = Q (∑ k, v i k • axis k) (axis j) := by
      simp only [he,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    _ = _ := by
      rw [Sobolev.sum_coord_axis,hv]
      simp [axis]

theorem observer_inverse_bound {B : Chart.Form Target} {T : Target}
    (hi : B.IsInvertible) (hs : ∀ u v, B u v = B v u) (ht : B T T = -1)
    (hB : ‖B.inverse‖ ≤ 8) (hT : ‖T‖ ≤ 2)
    {A : Matrix (Fin 4) (Fin 4) ℝ}
    (ha : ∀ i j, A i j = B (axis i) (axis j) + 2 * B (axis i) T * B (axis j) T)
    (i j : Fin 4) : |A⁻¹ i j| ≤ 16 := by
  rw [observer_inverse hi hs ht ha,Matrix.of_apply]
  have hproj : ‖(EuclideanSpace.proj i : Target →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact PiLp.norm_apply_le x i
  have h₁ : |B.inverse (EuclideanSpace.proj i) j| ≤ 8 := by
    rw [← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ _).trans ((B.inverse.le_opNorm _).trans ?_)
    exact (mul_le_mul hB hproj (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h₂ (k : Fin 4) : |T k| ≤ 2 :=
    (Real.norm_eq_abs _).ge.trans ((PiLp.norm_apply_le T k).trans hT)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine le_trans (b := (8:ℝ) + 2*2*2) ?_ (by norm_num)
  exact add_le_add h₁ (mul_le_mul (mul_le_mul_of_nonneg_left (h₂ i) (by norm_num))
    (h₂ j) (abs_nonneg _) (by norm_num))

theorem contraction_bound {q : ℕ} (a : (Fin q → Fin 4) → ℝ)
    {B : Matrix (Fin 4) (Fin 4) ℝ} (hb : ∀ i j, |B i j| ≤ 16) :
    (∑ I, ∑ J, a I * a J * ∏ k, B (I k) (J k)) ≤ 64 ^ q * ∑ I, a I ^ 2 := by
  have hsum : (∑ I, |a I|) ^ 2 ≤ 4 ^ q * ∑ I, a I ^ 2 := by
    simpa only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      Nat.cast_ofNat,sq_abs] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun I => |a I|))
  calc
    _ ≤ ∑ I, ∑ J, |a I| * |a J| * 16 ^ q := by
      refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,Finset.abs_prod]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod (s := Finset.univ) (f := fun k => |B (I k) (J k)|)
          (g := fun _ => (16:ℝ)) (fun _ _ => abs_nonneg _) (fun _ _ => hb _ _))
    _ = (∑ I, |a I|) ^ 2 * 16 ^ q := by
      simp_rw [← Finset.sum_mul,← Finset.mul_sum,sq,← Finset.sum_mul]
    _ ≤ 4 ^ q * (∑ I, a I ^ 2) * 16 ^ q :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by rw [mul_right_comm,← mul_pow]; norm_num

end Propagation
end Curvature
