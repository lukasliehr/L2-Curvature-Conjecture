import Curvature.Analysis.MatrixEstimates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global inverse of a small perturbation of the identity

Lemma 10.68 (`st:fd010-2:global-inverse`, part02.tex lines 10936–10995).
The contraction argument is global, while the smooth inverse theorem
is used separately at each image point. Determinants are taken on the
actual Fréchet derivatives.
-/

open Filter Metric Set
open scoped NNReal ContDiff Topology

noncomputable section

namespace Curvature

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → E} {b : ℝ}

omit [NormedSpace ℝ E] in
theorem perturbation_norm {v w : E} (h : ‖w‖ ≤ b * ‖v‖) :
    (1-b) * ‖v‖ ≤ ‖v+w‖ ∧ ‖v+w‖ ≤ (1+b) * ‖v‖ := by
  have he := norm_sub_norm_le v (v+w)
  rw [sub_add_cancel_left, norm_neg] at he
  constructor <;> linarith [norm_add_le v w]

theorem perturbation_dist (hu : Differentiable ℝ u) (h : ∀ x, ‖fderiv ℝ u x‖ ≤ b)
    (x y : E) :
    (1-b) * ‖x-y‖ ≤ ‖((id:E → E) + u) x - ((id:E → E) + u) y‖ ∧
      ‖((id:E → E) + u) x - ((id:E → E) + u) y‖ ≤ (1+b) * ‖x-y‖ := by
  have he := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hu z) (fun z _ => h z) (mem_univ y) (mem_univ x)
  simp only [Pi.add_apply, id_eq, add_sub_add_comm]
  exact perturbation_norm he

theorem perturbation_derivative (hu : Differentiable ℝ u) (h : ∀ x, ‖fderiv ℝ u x‖ ≤ b)
    (x v : E) :
    (1-b) * ‖v‖ ≤ ‖fderiv ℝ ((id:E → E) + u) x v‖ ∧
      ‖fderiv ℝ ((id:E → E) + u) x v‖ ≤ (1+b) * ‖v‖ := by
  rw [((hasFDerivAt_id x).add (hu x).hasFDerivAt).fderiv]
  exact perturbation_norm (((fderiv ℝ u x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)))

theorem perturbation_equiv [FiniteDimensional ℝ E] (hu : Differentiable ℝ u)
    (hb : b < 1) (h : ∀ x, ‖fderiv ℝ u x‖ ≤ b) (x : E) :
    ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = fderiv ℝ ((id:E → E) + u) x ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ (1-b)⁻¹ := by
  let L := fderiv ℝ ((id:E → E) + u) x
  have hp := sub_pos.mpr hb
  have ha (v : E) : ‖v‖ ≤ (1-b)⁻¹ * ‖L v‖ :=
    (le_inv_mul_iff₀ hp).mpr (perturbation_derivative hu h x v).1
  let C : ℝ≥0 := ⟨(1-b)⁻¹, inv_nonneg.mpr hp.le⟩
  have hi := (L.antilipschitz_of_bound (K := C) ha).injective
  let e := (LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv
  refine ⟨e, rfl, ContinuousLinearMap.opNorm_le_bound _ C.property fun v => ?_⟩
  have he : L (e.symm v) = v := e.apply_symm_apply _
  exact (ha (e.symm v)).trans_eq (congrArg (fun w => (1-b)⁻¹ * ‖w‖) he)

theorem perturbation_inverse [CompleteSpace E] [FiniteDimensional ℝ E]
    (hu : ContDiff ℝ ∞ u) (hb₀ : 0 ≤ b) (hb : b < 1) (h : ∀ x, ‖fderiv ℝ u x‖ ≤ b) :
    ∃ Q : E → E, Function.LeftInverse Q (id + u) ∧ Function.RightInverse Q (id + u) ∧
      ContDiff ℝ ∞ Q := by
  let K : ℝ≥0 := ⟨b, hb₀⟩
  have hd := hu.differentiable (by simp)
  have hl : LipschitzWith K u :=
    lipschitzWith_of_nnnorm_fderiv_le hd (fun x => NNReal.coe_le_coe.mp (h x))
  have hc (y : E) : ContractingWith K (fun x => y - u x) :=
    ⟨NNReal.coe_lt_coe.mp hb, by simpa only [zero_add] using (LipschitzWith.const y).sub hl⟩
  let Q (y : E) := ContractingWith.fixedPoint _ (hc y)
  have hQ (y : E) : y - u (Q y) = Q y := (hc y).fixedPoint_isFixedPt
  have hr : Function.RightInverse Q (id + u) :=
    fun y => (sub_eq_iff_eq_add.mp (hQ y)).symm
  have hl' : Function.LeftInverse Q (id + u) := by
    intro x
    exact ((hc (((id:E → E) + u) x)).fixedPoint_unique (x := x) (add_sub_cancel_right _ _)).symm
  refine ⟨Q, hl', hr, contDiff_iff_contDiffAt.mpr fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hr.surjective y
  obtain ⟨e, he, _⟩ := perturbation_equiv hd hb h x
  have hB : ContDiffAt ℝ ∞ ((id:E → E) + u) x := (contDiff_id.add hu).contDiffAt
  have hD : HasFDerivAt (id + u) e.toContinuousLinearMap x :=
    he.symm ▸ (hB.differentiableAt (by simp)).hasFDerivAt
  apply (hB.to_localInverse hD (by simp)).congr_of_eventuallyEq
  filter_upwards [(hB.hasStrictFDerivAt' hD (by simp)).eventually_right_inverse] with z hz
  exact hl'.injective ((hr z).trans hz.symm)

end

theorem euclidean_det_bounds {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ v, a * ‖v‖ ≤ ‖L v‖ ∧ ‖L v‖ ≤ b * ‖v‖) :
    a ^ n ≤ |L.toLinearMap.det| ∧ |L.toLinearMap.det| ≤ b ^ n := by
  let A := Matrix.toEuclideanLin.symm L.toLinearMap
  have he : euclideanOperator A = L :=
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun
      (Matrix.toEuclideanLin.apply_symm_apply L.toLinearMap) v
  have h' := matrix_det_bounds (A := A) ha hab (by rw [he]; exact h)
  rw [← euclideanOperator_det, he] at h'
  exact h'

/-- The end-coordinate statement, with the dimension left arbitrary. -/
theorem global_inverse {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ ∞ u) {b : ℝ} (hb₀ : 0 ≤ b) (hb : b < 1)
    (h : ∀ x, ‖fderiv ℝ u x‖ ≤ b) :
    ∃ Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Function.LeftInverse Q (id + u) ∧ Function.RightInverse Q (id + u) ∧ ContDiff ℝ ∞ Q ∧
      (∀ x y, (1-b) * ‖x-y‖ ≤ ‖(x + u x) - (y + u y)‖ ∧
        ‖(x + u x) - (y + u y)‖ ≤ (1+b) * ‖x-y‖) ∧
      (∀ x, ‖(fderiv ℝ (id + u) x).inverse‖ ≤ (1-b)⁻¹ ∧
        (1-b)^n ≤ |(fderiv ℝ (id+u) x).toLinearMap.det| ∧
        |(fderiv ℝ (id+u) x).toLinearMap.det| ≤ (1+b)^n) ∧
      (u 0 = 0 → b ≤ 1/2 → ∀ y, 2/3 * ‖y‖ ≤ ‖Q y‖ ∧ ‖Q y‖ ≤ 2 * ‖y‖) := by
  obtain ⟨Q, hl, hr, hs⟩ := perturbation_inverse hu hb₀ hb h
  have hd := hu.differentiable (by simp)
  refine ⟨Q, hl, hr, hs, perturbation_dist hd h, fun x => ?_, fun h₀ hh y => ?_⟩
  · obtain ⟨e, he, hi⟩ := perturbation_equiv hd hb h x
    refine ⟨?_, euclidean_det_bounds _ (sub_pos.mpr hb) (by linarith)
      (perturbation_derivative hd h x)⟩
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact hi
  · have hm := perturbation_dist hd h (Q y) 0
    rw [hr y, show ((id:EuclideanSpace ℝ (Fin n) → _) + u) 0 = 0 by simp [h₀], sub_zero, sub_zero] at hm
    have h₁ := mul_le_mul_of_nonneg_right hh (norm_nonneg (Q y))
    constructor <;> linarith [hm.1, hm.2]

end Curvature
