import Mathlib.Algebra.Order.Chebyshev
import Curvature.Graph.Intrinsic.Bounds.Basic
import Curvature.Graph.FirstJets
import Curvature.Geometry.Contraction

/-!
# Uniform contraction in an ambient frame

For `st:a15-induced:persistence`, raising a covector with the
observer metric adds the rank-one term from the unit normal.
The Euclidean array index includes all ambient derivative slots.
-/

open Filter Set Module
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph.Intrinsic
open Sobolev (axis)

theorem observer_inv {B : Chart.Form Einstein.X} {u : Einstein.X}
    (hi : B.IsInvertible) (hs : ∀ a b, B a b = B b a) (hu : B u u = -1)
    {A : RicciCoordinates.Mat 4}
    (hA : ∀ i j, A i j = B (axis i) (axis j) + 2 * B (axis i) u * B (axis j) u) :
    A⁻¹ = Matrix.of fun i j => B.inverse (EuclideanSpace.proj i) j + 2*u i*u j := by
  let v (i : Fin 4) := B.inverse (EuclideanSpace.proj i) + (2*u i) • u
  let F := Observer.form B.toBilinForm u
  have he (i j) : A i j = F (axis i) (axis j) :=
    (hA i j).trans (Observer.form_apply B.toBilinForm u _ _).symm
  have h (i : Fin 4) (x : Einstein.X) : F (v i) x = x i := by
    unfold F
    rw [Observer.form_apply]
    change B (v i) x + 2 * B (v i) u * B x u = x i
    simp only [v,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hi.self_apply_inverse,
      hu,hs x u]
    change x i + 2*u i * B u x + 2*(u i + 2*u i * -1) * B u x = x i
    ring
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  change ∑ k, v i k * A k j = _
  calc
    _ = F (∑ k, v i k • axis k) (axis j) := by
      simp only [he,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    _ = _ := by
      rw [Sobolev.sum_coord_axis,h]
      simp [axis]

theorem observer_bound {B : Chart.Form Einstein.X} {u : Einstein.X}
    (hi : B.IsInvertible) (hs : ∀ a b, B a b = B b a) (hu : B u u = -1)
    {A : RicciCoordinates.Mat 4}
    (hA : ∀ i j, A i j = B (axis i) (axis j) + 2 * B (axis i) u * B (axis j) u)
    {M K : ℝ} (hB : ‖B.inverse‖ ≤ M) (hN : ‖u‖ ≤ K) (i j : Fin 4) :
    |A⁻¹ i j| ≤ M + 2*K^2 := by
  have hp : ‖(EuclideanSpace.proj i : Einstein.X →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact PiLp.norm_apply_le x i
  have h₁ : |B.inverse (EuclideanSpace.proj i) j| ≤ M := by
    rw [← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ _).trans ((B.inverse.le_opNorm _).trans ?_)
    exact (mul_le_of_le_one_right (norm_nonneg _) hp).trans hB
  have h₂ (k) : |u k| ≤ K := (Real.norm_eq_abs _).ge.trans ((PiLp.norm_apply_le u k).trans hN)
  rw [observer_inv hi hs hu hA,Matrix.of_apply]
  refine (abs_add_le ..).trans (add_le_add h₁ ?_)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h₂ i) (h₂ j) (abs_nonneg _)
    ((norm_nonneg _).trans hN)) (by norm_num)

theorem array_bound {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) (G : ι → ι → ℝ)
    {A : ℝ} (ha : 0 ≤ A) (hG : ∀ i j, |G i j| ≤ A) :
    (∑ i, ∑ j, u i * u j * G i j) ≤ (Fintype.card ι : ℝ) * A * ‖u‖^2 := by
  have h : (∑ i, |u i|)^2 ≤ (Fintype.card ι : ℝ) * ‖u‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Finset.card_univ,sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |u i|))
  calc
    _ ≤ ∑ i, ∑ j, |u i| * |u j| * A := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (hG i j) (by positivity)
    _ = (∑ i, |u i|)^2 * A := by
      simp_rw [← Finset.sum_mul,← Finset.mul_sum,sq,← Finset.sum_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right h ha).trans_eq (mul_right_comm _ _ _)

end Curvature.Graph.Intrinsic
