import Curvature.Graph.FirstJets.Basic

/-!
# The closed slope range

For `st:fd030-3:coefficients`, the constants are chosen before
the metric, time, label and slope. The extremal slope is allowed.
Use the raised slope itself when estimating the dual length.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Real
noncomputable section

namespace Curvature.Graph.FirstJets
open Sobolev (axis)
open Einstein (point spacetime spacePart Sym Mat admissible)
open RicciCoordinates (form)


def graphForm (H : Chart.Form X) (n : ℝ) (p : Slope) : Chart.Form X :=
  H - n^2 • p.smulRight p

theorem graphForm_apply (H : Chart.Form X) (n : ℝ) (p : Slope) (u v : X) :
    graphForm H n p u v = H u v - n^2 * (p u * p v) := rfl

structure Bounds (C a n : ℝ) (H : Chart.Form X) : Prop where
  one : 1 ≤ C
  lapse : n ∈ Icc C⁻¹ C
  invertible : H.IsInvertible
  compare : ∀ v, (A₀ C a)⁻¹ * ‖v‖^2 ≤ H v v ∧ H v v ≤ A₀ C a * ‖v‖^2

namespace Bounds

variable {C a n : ℝ} {H : Chart.Form X} {p : Slope} (b : Bounds C a n H)
    (hp : ‖p‖ ≤ slope C a)
include b

theorem positive : 0 < n := (inv_pos.mpr (zero_lt_one.trans_le b.one)).trans_le b.lapse.1

theorem nonneg (v : X) : 0 ≤ H v v :=
  (mul_nonneg (inv_nonneg.mpr (A₀_pos b.one a).le) (sq_nonneg _)).trans (b.compare v).1

include hp

theorem small : n^2 * ‖p‖^2 ≤ (1/4:ℝ) * (A₀ C a)⁻¹ := by
  have hc := zero_lt_one.trans_le b.one
  have hh := A₀_pos b.one a
  refine (mul_le_mul (pow_le_pow_left₀ b.positive.le b.lapse.2 2)
    (pow_le_pow_left₀ (norm_nonneg _) hp 2) (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [slope,Ch,inv_pow,mul_pow,mul_pow,Real.sq_sqrt hh.le]
  field_simp
  ring

theorem loss (v : X) : n^2 * p v ^ 2 ≤ H v v / 4 := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (p.le_opNorm v) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at hh
  calc
    _ ≤ n^2 * (‖p‖^2 * ‖v‖^2) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = n^2 * ‖p‖^2 * ‖v‖^2 := (mul_assoc _ _ _).symm
    _ ≤ (1/4:ℝ) * (A₀ C a)⁻¹ * ‖v‖^2 :=
      mul_le_mul_of_nonneg_right (b.small hp) (sq_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; linarith [(b.compare v).1]

theorem dual_square : n^2 * p (H.inverse p) ≤ 1/4 := by
  have he := b.nonneg (H.inverse p)
  have hh := b.loss hp (H.inverse p)
  rw [b.invertible.self_apply_inverse] at he hh
  rcases he.eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    norm_num
  apply (mul_le_mul_iff_left₀ hz).mp
  linarith

theorem dual : n * √(p (H.inverse p)) ≤ 1/2 := by
  have he := b.nonneg (H.inverse p)
  rw [b.invertible.self_apply_inverse] at he
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,Real.sq_sqrt he]
  exact (b.dual_square hp).trans_eq (by norm_num)

theorem gap : (n^2)⁻¹ - p (H.inverse p) ≥ 3/4 * (n^2)⁻¹ := by
  have hn := sq_pos_of_pos b.positive
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_left_comm,mul_inv_cancel₀ hn.ne',mul_sub,mul_inv_cancel₀ hn.ne']
  linarith [b.dual_square hp]

theorem form_bounds (v : X) :
    (3/4:ℝ) * H v v ≤ graphForm H n p v v ∧
    (gramBound C a)⁻¹ * ‖v‖^2 ≤ graphForm H n p v v ∧
    graphForm H n p v v ≤ gramBound C a * ‖v‖^2 := by
  have he : (gramBound C a)⁻¹ = (3/4:ℝ) * (A₀ C a)⁻¹ := by
    rw [gramBound,inv_div]
    ring
  rw [graphForm_apply,← sq,he,mul_assoc]
  have hl := b.loss hp v
  obtain ⟨hl',hu⟩ := b.compare v
  have hn := b.nonneg v
  unfold gramBound
  refine ⟨by linarith,by linarith,?_⟩
  linarith [mul_nonneg (sq_nonneg n) (sq_nonneg (p v))]

end Bounds
end Curvature.Graph.FirstJets
