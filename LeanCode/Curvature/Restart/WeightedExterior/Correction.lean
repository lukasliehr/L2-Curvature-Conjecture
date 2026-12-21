import Curvature.Restart.WeightedExterior.Identity
import Curvature.Restart.WeightedExterior.Trace

/-!
# Pointwise errors from differentiating the elliptic coefficients

One derivative can fall on either multiplier or either inverse
matrix. Keep one undifferentiated multiplier on the Hessian.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Transport (Diff)

def source (g k : X → Mat) (m n : X → ℝ) (x : X) :=
  v n x + m x * u g k x * (u g k x + v n x)

def target (m n : X → ℝ) (x : X) := m x * ‖D 2 n x‖

def rateA (Λ M : ℝ) := 2*M*Λ^2 + 2*Λ^3

theorem rateA_nonneg {Λ M : ℝ} (hΛ : 1 ≤ Λ) (hM : 1 ≤ M) : 0 ≤ rateA Λ M := by
  unfold rateA
  have := zero_lt_one.trans_le hΛ
  have := zero_lt_one.trans_le hM
  positivity

theorem abs₄ (f : Four → ℝ) {a : ℝ} (h : ∀ i j r t, |f (i,j,r,t)| ≤ a) :
    |∑ z, f z| ≤ 81*a := by
  simp only [Fintype.sum_prod_type]
  exact (abs_three _ fun i => abs_three _ fun j => abs_three _ fun r =>
    abs_three _ (h i j r)).trans_eq (by ring)

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

namespace Slice
variable (h : Slice R Λ M g k n)
include h

variable (hm : Multiplier R M m)
include hm

omit h in
theorem source_nonneg (g k : X → Mat) (n : X → ℝ) (hx : x ∈ exterior R) :
    0 ≤ source g k m n x := by
  have := hm.nonneg x hx
  unfold source u v
  positivity

theorem coeff_part_bound (hx : x ∈ exterior R) (i j r t a : Idx) :
    |part a (coeff g m i j r t) x| ≤
      (M * m x + m x * M) * Λ * Λ +
        m x * m x * (Λ^2 * ‖D 1 g x‖) * Λ +
        m x * m x * Λ * (Λ^2 * ‖D 1 g x‖) := by
  have hh := Diff.of_smooth hm.smooth hx a
  have hd := (((hh.mul hh).mul (Diff.of_smooth (h.smooth_a i r) hx a)).mul
    (Diff.of_smooth (h.smooth_a j t) hx a)).2
  have hp := hm.nonneg x hx
  have hΛ := zero_lt_one.trans_le h.metric.lower
  have hM := zero_lt_one.trans_le h.one
  have ha : |part a m x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (part_le m x a).trans (hm.gradient x hx)
  unfold coeff
  rw [hd]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,← add_mul (_ * Λ) _ Λ]
  have h₀ : |part a m x * m x + m x * part a m x| ≤ M * m x + m x * M := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hp]
    gcongr
  refine add_le_add (mul_le_mul ((abs_add_le ..).trans ?_) (h.inv_le hx _ _) (abs_nonneg _)
    (by positivity)) ?_
  · simp only [abs_mul,abs_of_nonneg hp]
    gcongr
    · exact h.inv_le hx _ _
    · exact h.inverse_part_le hx _ _ _
  · simp only [abs_mul,abs_of_nonneg hp]
    gcongr
    · exact h.inv_le hx _ _
    · exact h.inverse_part_le hx _ _ _

theorem correction_bound (hx : x ∈ exterior R) (i j r t : Idx) :
    |correction n (coeff g m i j r t) i j r t x| ≤
      2 * rateA Λ M * source g k m n x * target m n x := by
  have hp := hm.nonneg x hx
  have hΛ := zero_lt_one.trans_le h.metric.lower
  have hM := zero_lt_one.trans_le h.one
  let A := coeff g m i j r t
  have hs (a p q) : |part j n x| * |part a A x * N n p q x| ≤
      rateA Λ M * source g k m n x * target m n x := by
    rw [abs_mul,← Real.norm_eq_abs (part j n x),← Real.norm_eq_abs (N n p q x)]
    have hi : ‖N n p q x‖ ≤ ‖D 2 n x‖ := second_le n x _ _
    refine le_trans (mul_le_mul (part_le n x j) (mul_le_mul (h.coeff_part_bound hm hx i j r t a)
      hi (norm_nonneg _) (by positivity)) (by positivity) (norm_nonneg _)) ?_
    unfold rateA source u v target
    rw [← sub_nonneg]
    ring_nf
    positivity
  rw [correction,abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add (hs t i r) (hs i r t)).trans_eq (by ring)

end Slice
end Curvature.Restart.Exterior
