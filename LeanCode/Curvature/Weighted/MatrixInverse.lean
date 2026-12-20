import Curvature.Weighted.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Differentiating a matrix inverse

Lemma 5.4, `st:fm005-1:matrix-inverse`, part01.tex lines 7580–7593.
We give the derivative in every direction for real matrices equipped
with the Frobenius norm. Cartesian partial derivatives are its values
at the coordinate basis vectors.
-/

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace Curvature.Weighted

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set X} {m : ℕ∞ω}
    {g : X → Matrix ι ι ℝ}

theorem matrix_inverse (hU : IsOpen U) (hm : 1 ≤ m) (hg : ContDiffOn ℝ m g U)
    (hi : ∀ x ∈ U, (g x).det ≠ 0) :
    ContDiffOn ℝ m (fun x => (g x)⁻¹) U ∧
    ∀ x ∈ U, ∀ v, fderiv ℝ (fun y => (g y)⁻¹) x v =
      -(g x)⁻¹ * fderiv ℝ g x v * (g x)⁻¹ := by
  have hu (x : X) (hx : x ∈ U) : IsUnit (g x) :=
    (g x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hi x hx))
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  constructor
  · apply hU.contDiffOn_iff.mpr
    intro x hx
    exact (contDiffAt_ringInverse ℝ (hu x hx).unit).comp x (hg.contDiffAt (hU.mem_nhds hx))
  · intro x hx v
    have hg' := (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt
      (zero_lt_one.trans_le hm).ne'
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) (hu x hx).unit).comp x hg'.hasFDerivAt
    change fderiv ℝ (Ring.inverse ∘ g) x v = _
    erw [h.fderiv, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      neg_mul, neg_mul]
    rw [show Ring.inverse (g x) = ↑((hu x hx).unit⁻¹) from Ring.inverse_unit (hu x hx).unit]
    rfl

theorem inverse_partial {g : X → Matrix (Fin 3) (Fin 3) ℝ}
    (hU : IsOpen U) (hm : 1 ≤ m) (hg : ContDiffOn ℝ m g U)
    (hi : ∀ x ∈ U, (g x).det ≠ 0) (x : X) (hx : x ∈ U) (i : Fin 3) :
    fderiv ℝ (fun y => (g y)⁻¹) x (EuclideanSpace.single i 1) =
      -(g x)⁻¹ * fderiv ℝ g x (EuclideanSpace.single i 1) * (g x)⁻¹ :=
  (matrix_inverse hU hm hg hi).2 x hx _

end Curvature.Weighted
