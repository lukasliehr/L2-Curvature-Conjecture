import Curvature.Initial.PacketSobolev.Bounds

/-!
# Cartesian Sobolev estimates for a smooth scalar profile

Lemma `st:scalar-assembly:selected-packet:words`. The cost is fixed
before the input and independent of the number of array components.
The two derivative norms below are operator norms. The coordinate
estimates in `PacketSobolev.Bounds` give the square sums as well by
summing over the three input axes.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PacketSobolev
open Angular (Sphere Space)
open PacketInput (Parameters Input H2real)
open DiagonalCaps (Geometry H1real)
open Sobolev (L2Class Hs axis)

def allowance (C : ℝ) :=
  max (max (Sobolev.embeddingConstant 3 2) 3)
    (max (4 * (3 * interpolation)) (max (3 * ENNReal.ofReal C) (4 * (3 * 3))))

theorem allowance_lt (C : ℝ) : allowance C < ⊤ := by
  have he := (Sobolev.embeddingConstant_lt_top_iff 3 2).mpr (by norm_num)
  have hi := interpolation_lt
  unfold allowance
  finiteness

def cost (C : ℝ) := (allowance C).toReal * C

theorem cost_pos {C : ℝ} (hC : 1 ≤ C) : 0 < cost C := by
  have ht : (3:ℝ≥0∞) ≤ allowance C := (le_max_right _ _).trans (le_max_left _ _)
  exact mul_pos (ENNReal.toReal_pos (lt_of_lt_of_le (by norm_num) ht).ne' (allowance_lt C).ne)
    (zero_lt_one.trans_le hC)

variable {P : Parameters} {ε : ℝ} (D : Input P ε)
    {ι : Type} [Fintype ι] {f : Space → EuclideanSpace ℝ ι}

structure Result (D : Input P ε) (f : Space → EuclideanSpace ℝ ι) : Prop where
  value (x : Space) : ‖f x‖ ≤ cost P.C * ε
  two : eLpNorm (fderiv ℝ f) 2 volume ≤ ENNReal.ofReal (cost P.C * ε)
  four : eLpNorm (fderiv ℝ f) 4 D.geometry.volumeG ≤ ENNReal.ofReal (cost P.C * ε)
  leaf (w : Sphere) : D.geometry.traceSup w (fderiv ℝ f) ≤ ENNReal.ofReal (cost P.C * ε)
  second : eLpNorm (fderiv ℝ (fderiv ℝ f)) 2 D.geometry.volumeG ≤ ENNReal.ofReal (cost P.C * ε)


theorem cost_eq :
    ENNReal.ofReal (cost P.C * ε) = allowance P.C * ENNReal.ofReal (P.C * ε) := by
  rw [cost,mul_assoc,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (allowance_lt _).ne]


theorem first (_D : Input P ε) (hs : ContDiff ℝ ∞ f) (he : ∀ x, 3/2 ≤ ‖x‖ → f x = 0)
    (hh : H1real f ≤ ENNReal.ofReal (P.C * ε)) :
    eLpNorm (fderiv ℝ f) 2 volume ≤ ENNReal.ofReal (cost P.C * ε) := by
  rw [cost_eq]
  exact (derivative_two hs (supported he)).trans
    (mul_le_mul' ((le_max_right _ _).trans (le_max_left _ _)) hh)

theorem second (hs : ContDiff ℝ ∞ f) (he : ∀ x, 3/2 ≤ ‖x‖ → f x = 0)
    (hh : H2real f ≤ ENNReal.ofReal (P.C * ε)) : Result D f := by
  have hc := supported he
  constructor
  · intro x
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_pos (cost_pos P.one) D.size.1).le,
      cost_eq,ofReal_norm]
    exact (two_point hs hc x).trans (mul_le_mul'
      ((le_max_left _ _).trans (le_max_left _ _)) hh)
  · rw [cost_eq]
    exact (two_two hs hc).trans (mul_le_mul' ((le_max_right _ _).trans (le_max_left _ _)) hh)
  · rw [cost_eq]
    refine (two_four hs hc D).trans ?_
    rw [← mul_assoc 3,← mul_assoc]
    exact mul_le_mul' ((le_max_left _ _).trans (le_max_right _ _)) hh
  · intro w
    rw [cost_eq]
    refine (two_leaf hs hc D w).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul' ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hh
  · rw [cost_eq]
    refine (two_second hs hc D).trans ?_
    rw [← mul_assoc 3,← mul_assoc]
    exact mul_le_mul' ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hh

end Curvature.Initial.PacketSobolev
