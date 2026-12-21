import Curvature.Registration.SmallGraph.Bounds.Causal

/-!
# Boost relative to the reference time normal

For `st:fe001-1:graphs` evaluate the nearly block diagonal row
directly on the inverse image of the clock covector. The resulting
strict timelike bound gives the boost estimate for the normal
characterized by unit length, time orientation and orthogonality.
-/

open Filter Module Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.SmallGraph.Bounds

open Einstein (X spacePart spacetime)
open Sobolev (axis)

variable {G G₀ : Chart.Form X} {S W N : X} {A B : ℝ}

abbrev clock : X →L[ℝ] ℝ := EuclideanSpace.proj 0

theorem clock_bound : ‖clock‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le w 0

theorem normal_component (hs : ‖S-axis 0‖ ≤ 1/100) : S 0 ≤ 101/100 := by
  have hh := (PiLp.norm_apply_le (S - axis 0) 0).trans hs
  rw [Real.norm_eq_abs,PiLp.sub_apply,show (axis (0:Fin 4)) 0 = 1 by simp [axis],abs_le] at hh
  linarith

variable (h₀ : ∀ w, G₀ (axis 0) w = -w 0)
    (hnear : ‖G-G₀‖ ≤ 1/100) (hs : ‖S-axis 0‖ ≤ 1/100)
    (hinv : G.IsInvertible) (hbound : ‖G.inverse‖ ≤ 8) (hgs : ∀ v w, G v w = G w v)

include h₀ hnear hinv hbound hgs

theorem inverse_time : 1/8 < -(G.inverse clock) 0 := by
  let v := G.inverse clock
  have hv : ‖v‖ ≤ 8 := (G.inverse.le_of_opNorm_le hbound clock).trans
    (mul_le_of_le_one_right (by norm_num) clock_bound)
  have he : G (axis 0) v = 1 := by
    rw [hgs,show v = _ from rfl,hinv.self_apply_inverse]
    simp [clock,axis]
  have hh := ((G-G₀) (axis 0)).le_of_opNorm_le ((G-G₀).le_of_opNorm_le hnear _) v
  rw [Real.norm_eq_abs,sub_apply,sub_apply,he,h₀,Sobolev.norm_axis,mul_one,abs_le] at hh
  change (1:ℝ)/8 < -v 0
  linarith

include hs in
theorem boost :
    -G S (-(Real.sqrt (-(G.inverse clock) 0))⁻¹ • G.inverse clock) ≤ 4 := by
  have hi := inverse_time h₀ hnear hinv hbound hgs
  let d := Real.sqrt (-(G.inverse clock) 0)
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hlo : 1/3 ≤ d := by
    apply le_of_sq_le_sq _ hd.le
    rw [show d^2 = _ from Real.sq_sqrt (by linarith : 0 ≤ -(G.inverse clock) 0)]
    linarith
  rw [map_smul,smul_eq_mul,hgs,hinv.self_apply_inverse,neg_mul,neg_neg]
  change d⁻¹ * S 0 ≤ 4
  rw [inv_mul_le_iff₀ hd]
  linarith [normal_component hs]

omit h₀ hnear hbound hgs in
theorem normal_formula (hn : G N N = -1) (hf : G N (axis 0) < 0)
    (ho : ∀ w : X, w 0 = 0 → G N w = 0) :
    N = -(Real.sqrt (-(G.inverse clock) 0))⁻¹ • G.inverse clock := by
  let c := -G N (axis 0)
  have hc : 0 < c := neg_pos.mpr hf
  have he : G N = (-c) • clock := by
    apply ContinuousLinearMap.ext
    intro w
    have hh := ho (w - w 0 • axis 0) (by simp [axis])
    rw [map_sub,map_smul,smul_eq_mul] at hh
    change G N w = -(-G N (axis 0)) * w 0
    rw [neg_neg,mul_comm]
    exact sub_eq_zero.mp hh
  have hN : N = (-c) • G.inverse clock := by
    apply hinv.injective
    rw [he,map_smul,hinv.self_apply_inverse]
  have hsq : c ^ 2 * (-(G.inverse clock) 0) = 1 := by
    rw [he,smul_apply,smul_eq_mul,hN,map_smul,smul_eq_mul] at hn
    change -c * (-c * (G.inverse clock) 0) = -1 at hn
    nlinarith
  have hd : -(G.inverse clock) 0 = (c⁻¹)^2 := by rw [inv_pow]; exact eq_inv_of_mul_eq_one_right hsq
  rw [hd,Real.sqrt_sq (inv_nonneg.mpr hc.le),inv_inv]
  exact hN

include hs in
theorem boost_of_unit (hn : G N N = -1) (hf : G N (axis 0) < 0)
    (ho : ∀ w : X, w 0 = 0 → G N w = 0) : -G S N ≤ 4 := by
  rw [normal_formula hinv hn hf ho]
  exact boost h₀ hnear hs hinv hbound hgs

end Curvature.Registration.SmallGraph.Bounds
