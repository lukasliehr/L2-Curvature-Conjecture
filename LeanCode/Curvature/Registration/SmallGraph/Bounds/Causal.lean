import Curvature.Registration.SmallGraph.Bounds.Basic

/-!
# Orthogonal vectors and the causal speed on a small graph

In `st:fe001-1:graphs`, the spatial lower bound and the small tilt
make the physical orthogonal complement uniformly positive. Splitting
off the normal part gives the speed estimate, also for the zero vector.
-/

open Filter Module Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.SmallGraph.Bounds

open Einstein (X spacePart spacetime)
open Sobolev (axis)

variable {G G₀ : Chart.Form X} {S W N : X} {A B : ℝ}

variable (hG : ‖G‖ ≤ 8) (h₀ : ∀ w, G₀ (axis 0) w = -w 0)
    (hnear : ‖G-G₀‖ ≤ 1/100) (hs : ‖S-axis 0‖ ≤ 1/100)
    (hl : ∀ w : X, w 0 = 0 → ‖w‖ ^ 2 / 4 ≤ G₀ w w)
    (hsym : ∀ v w, G₀ v w = G₀ w v)

include h₀ hl hsym in
theorem lower (w : X) :
    ‖w‖ ^ 2 / 4 - 5/4 * (w 0) ^ 2 ≤ G₀ w w := by
  have hh := hl (spacetime (0, spacePart w)) rfl
  rw [spatial_norm,← remove_time] at hh
  rw [map_sub G₀,sub_apply,map_smul G₀,smul_apply,smul_eq_mul,h₀] at hh
  rw [map_sub (G₀ w),map_smul (G₀ w),smul_eq_mul,hsym w (axis 0),h₀] at hh
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
    show (axis (0:Fin 4)) 0 = 1 by simp [axis]] at hh
  rw [norm_sq]
  linarith

include hG h₀ hnear hs hl hsym

theorem orthogonal (hw : G S W = 0) :
    |W 0| ≤ 9/100 * ‖W‖ ∧ ‖W‖^2 / 5 ≤ G W W := by
  have hh := row_close hG h₀ hnear S W
  rw [hw,zero_add] at hh
  have ht : |W 0| ≤ 9/100 * ‖W‖ :=
    hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hd := ((G-G₀) W).le_of_opNorm_le ((G-G₀).le_of_opNorm_le hnear W) W
  rw [sub_apply,sub_apply,Real.norm_eq_abs,abs_le] at hd
  have hx := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hx
  exact ⟨ht,by nlinarith [lower h₀ hl hsym W,hd.1,sq_nonneg ‖W‖]⟩

theorem orthogonal_length (hw : G S W = 0) (hA : 0 ≤ A) (hh : G W W ≤ A^2) :
    ‖W‖ ≤ Real.sqrt 5 * A := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  linarith [(orthogonal hG h₀ hnear hs hl hsym hw).2]

theorem speed (hgs : ∀ v w, G v w = G w v) (hunit : G S S = -1)
    (hv : G W W ≤ 0) (hpair : G S W ≤ 0) :
    ‖spacePart W‖ ≤ 4 * (-G S W) := by
  let c := -G S W
  let V := W - c • S
  have hc : 0 ≤ c := neg_nonneg.mpr hpair
  have ho : G S V = 0 := by
    rw [show V = W - c • S from rfl,map_sub,map_smul,smul_eq_mul,hunit]
    unfold c
    ring
  have hm : G V V ≤ c^2 := by
    change G (W - c • S) V ≤ _
    rw [map_sub G,sub_apply,map_smul G,smul_apply,smul_eq_mul,ho,mul_zero,sub_zero]
    unfold V
    rw [map_sub,map_smul,smul_eq_mul,hgs W S]
    unfold c
    nlinarith
  have hn := orthogonal_length hG h₀ hnear hs hl hsym ho hc hm
  have hi : ‖spacePart S‖ ≤ 1/100 := by
    have hu := (space_le (S - axis 0)).trans hs
    rwa [spatial_part_sub,spatial_part_axis,sub_zero] at hu
  have he : spacePart W = spacePart V + c • spacePart S := by
    change spacePart W = (spacePart W - c • spacePart S) + c • spacePart S
    rw [sub_add_cancel]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hc]
  have hr : Real.sqrt 5 ≤ 3 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  change _ ≤ 4 * c
  nlinarith [space_le V,mul_le_mul_of_nonneg_right hr hc,mul_le_mul_of_nonneg_left hi hc]

end Curvature.Registration.SmallGraph.Bounds
