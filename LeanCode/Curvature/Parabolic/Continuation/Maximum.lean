import Curvature.Parabolic.Continuation.Background
import Curvature.Parabolic.GraphSetting
import Curvature.Graph.Extremum

/-!
# The spatial maximum test on a plane

Lemma 21.3 (`st:paracont-a:max-facts`). Apply the second derivative
test in every direction. A matrix square root realizes the elliptic
contraction as a sum of the same quadratic tests. The arbitrary
connection term disappears before the contraction.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation.Maximum
open Curvature.Graph.Tangency (minimum_hessian contraction_nonnegative)
open Sobolev (Domain axis)
open Graph (Plane)
open RicciCoordinates (Mat)

variable {u : Plane → ℝ} {y : Plane}

def second (u : Plane → ℝ) (y : Plane) : Mat 2 :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ u) y (axis i) (axis j)

theorem second_eq (hu : ContDiffAt ℝ 2 u y) (i j : Fin 2) :
    second u y i j = fderiv ℝ (fun x => fderiv ℝ u x (axis j)) y (axis i) :=
  (GeometryBackground.mixed_second hu (axis i) (axis j)).1.symm

theorem first_zero (hm : IsLocalMax u y) (i : Fin 2) :
    fderiv ℝ u y (axis i) = 0 := by
  rw [hm.fderiv_eq_zero]
  rfl

theorem quadratic (hu : ContDiffAt ℝ 2 u y) (hm : IsLocalMax u y) (v : Plane) :
    fderiv ℝ (fderiv ℝ u) y v v ≤ 0 := by
  have h := minimum_hessian (f := -u) hu.neg hm.neg v
  have he : fderiv ℝ (-u) = -fderiv ℝ u := funext fun _ => fderiv_neg
  simpa only [he,fderiv_neg,_root_.neg_apply,neg_nonneg] using h

theorem negative_semidefinite (hu : ContDiffAt ℝ 2 u y) (hm : IsLocalMax u y) :
    (-second u y).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    exact congrArg Neg.neg (GeometryBackground.mixed_second hu (axis j) (axis i)).2
  intro x
  have h := neg_nonneg.mpr (quadratic hu hm (∑ i, x i • axis i))
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,
    smul_eq_mul] at h
  rw [star_trivial,neg_mulVec,dotProduct_neg]
  simp only [second,dotProduct,mulVec,of_apply,Finset.mul_sum] at h ⊢
  rw [Finset.sum_comm]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h

theorem contraction (hu : ContDiffAt ℝ 2 u y) (hm : IsLocalMax u y) {A : Mat 2}
    (ha : A.PosSemidef) :
    (∑ i, ∑ j, A i j * second u y i j) ≤ 0 := by
  have h := contraction_nonnegative ha (B := -fderiv ℝ (fderiv ℝ u) y)
    (fun v => show 0 ≤ -(fderiv ℝ (fderiv ℝ u) y v v) from neg_nonneg.mpr (quadratic hu hm v))
  simpa only [second,Matrix.of_apply,_root_.neg_apply,mul_neg,
    Finset.sum_neg_distrib,neg_nonneg] using h

theorem maximum (hu : ContDiff ℝ 2 u) (hm : ∀ x, u x ≤ u y) :
    (∀ i, fderiv ℝ u y (axis i) = 0) ∧ (-second u y).PosSemidef ∧
      ∀ A : Mat 2, A.PosDef → ∀ Γ : Fin 2 → Fin 2 → Fin 2 → ℝ,
        (∑ i, ∑ j, A i j * (second u y i j -
          ∑ l, Γ l i j * fderiv ℝ u y (axis l))) ≤ 0 := by
  have h : IsLocalMax u y := Filter.Eventually.of_forall hm
  refine ⟨first_zero h,negative_semidefinite hu.contDiffAt h,fun A ha Γ => ?_⟩
  simpa only [first_zero h,mul_zero,Finset.sum_const_zero,sub_zero] using
    contraction hu.contDiffAt h ha.posSemidef

end Curvature.Parabolic.Continuation.Maximum
