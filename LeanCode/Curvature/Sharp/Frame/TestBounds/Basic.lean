import Curvature.Heat.Plane.Covectors
import Curvature.Sobolev.ThreeSmooth
import Curvature.Sharp.Frame.Connection
import Curvature.Sharp.Frame.Pivot
import Curvature.Sharp.Sobolev.Real

/-!
# Compact frame tests and their norms

For `sc:sharp:frame-comparison` (ii), keep the Lebesgue and
leaf measures separate. The correction at each of the two axes
uses at most r connection terms. No derivative of the density
is required.
-/

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis Hs Gradient Complexified classicalGradient)
open Sobolev.Complexified (embed)
open PlaneSobolev (C)
variable {K : ℝ} {r : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 550000

def correctionCost (K : ℝ) (r : ℕ) := (√2 * r * √K) * K * C (1/2)
def orderOne (K : ℝ) (r : ℕ) := |K| * (4 + correctionCost K r ^ 2)
theorem orderOne_nonneg (K : ℝ) (r : ℕ) : 0 ≤ orderOne K r := by unfold orderOne; positivity

namespace Leaf
variable {M : ℝ≥0∞} (L : Leaf K M)

def gradLength (f : X → ListSpace r) (x : X) :=
  ‖L.P.orthogonal x (Complexified (ListSpace r))
    (fun i => embed (L.derivative f x (axis i)))‖

def testNorm (f : X → ListSpace r) :=
  √((eLpNorm f 2 L.P.μ).toReal ^ 2 + (eLpNorm (L.gradLength f) 2 L.P.μ).toReal ^ 2)

def rows (f : X → ListSpace r) (x : X) : Gradient 2 (ListSpace r) :=
  WithLp.toLp 2 fun i => L.derivative f x (axis i)

def shiftRows (f : X → ListSpace r) (x : X) : Gradient 2 (ListSpace r) :=
  WithLp.toLp 2 fun i => L.correction x (axis i) (f x)

theorem rows_eq (f : X → ListSpace r) : L.rows f = classicalGradient f - L.shiftRows f := by
  funext x
  ext i : 1
  exact L.derivative_apply f x (axis i)

theorem gradLength_bounds (f : X → ListSpace r) (x : X) :
    ‖L.rows f x‖ ≤ √K * L.gradLength f x ∧ L.gradLength f x ≤ √K * ‖L.rows f x‖ := by
  have hh := L.P.form_comparison x (fun i => embed (L.derivative f x (axis i)))
  simp only [LinearIsometry.norm_map] at hh
  have hm : K⁻¹ * ‖L.rows f x‖ ^ 2 ≤ L.gradLength f x ^ 2 ∧
      L.gradLength f x ^ 2 ≤ K * ‖L.rows f x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact hh
  have hk := L.P.pos
  have hn : 0 ≤ L.gradLength f x := norm_nonneg _
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hk.le]
    exact (inv_mul_le_iff₀ hk).mp hm.1
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hk.le]
    exact hm.2

theorem change_bound (f : X → ListSpace r) (x : X) :
    ‖L.shiftRows f x‖ ≤ (√2 * r * √K) * L.length x * ‖f x‖ := by
  have hn := L.length_nonneg x
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (L.correction_bound x i (f x)) 2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring

theorem test_realizes (_L : Leaf K M) {f : X → ListSpace r} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ∃ u : Hs.realSpace 1 2 (ListSpace r), ⇑(Hs.realPhysical zero_le_one u) =ᵐ[volume] f := by
  let v := hk.toSchwartzMap hf
  refine ⟨Hs.ofRealSchwartz 1 v,?_⟩
  rw [Hs.realPhysical_ofSchwartz]
  exact v.coeFn_toLp 2

end Leaf
end Curvature.Sharp.Frame
