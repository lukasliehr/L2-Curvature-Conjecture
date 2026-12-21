import Curvature.Registration.Gauge.Buffer.Vertical

/-!
# Buffers for the return from a harmonic cone

For `st:registration:gauge-uniqueness`, use one time cylinder for all
vertical segments through the cap. The strict gap between the two cone
speeds absorbs the spatial displacement and the time distortion.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.Gauge
open Einstein
open Sobolev (axis Domain)

variable {b r C c : ℝ} {O : Set X}

theorem past_buffer {J : X → X} {R : ℝ} (hr : 0 < r) (hR : r < R)
    (ho : IsOpen O) (hs : cap 0 r ⊆ O) (hj : ContDiffOn ℝ ∞ J O)
    (hi : ∀ y ∈ ball 0 R, point 0 y ∈ O → J (point 0 y) = point b y)
    (hd : ∀ x ∈ cap 0 r, fderiv ℝ J x = ContinuousLinearMap.id ℝ X) :
    ∃ W, IsOpen W ∧ cap 0 r ⊆ W ∧ ∀ x ∈ W, x 0 < 0 → J x 0 < b := by
  obtain ⟨T,S,hT,hS,he⟩ := vertical_buffer hr (by norm_num : (0:ℝ) < 1/2) ho hs hj hd
  let W := (fun x : X => x 0) ⁻¹' Ioo (-T) T ∩ spacePart ⁻¹' ball 0 (min R S)
  have hc : Continuous spacePart := (spacetime.symm.continuous.snd : Continuous
    (fun v => (spacetime.symm v).2))
  refine ⟨W,(isOpen_Ioo.preimage (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).continuous).inter
    (isOpen_ball.preimage hc),?_,?_⟩
  · intro x hx
    refine ⟨?_,?_⟩
    · rw [mem_preimage,hx.1]
      exact ⟨neg_neg_of_pos hT,hT⟩
    · exact mem_ball_zero_iff.mpr (hx.2.trans_lt (lt_min hR hS))
  intro x hx hn
  have ht : x 0 ∈ Icc (0-T) (0+T) := by
    simpa only [zero_sub,zero_add] using Ioo_subset_Icc_self (show x 0 ∈ Ioo (-T) T from hx.1)
  have hh := lt_min_iff.mp (mem_ball_zero_iff.mp hx.2)
  have hy : spacePart x ∈ closedBall 0 S := mem_closedBall_zero_iff.mpr hh.2.le
  have hi' := hi _ (mem_ball_zero_iff.mpr hh.1)
    (he 0 (by constructor <;> linarith) _ hy).1
  have hd' := (he _ ht _ hy).2
  rw [point_spacePart,hi',sub_zero] at hd'
  have hu := (abs_le.mp (displacement hd').1).2
  rw [abs_of_neg hn] at hu
  linarith

private theorem speed_gap {D : ℝ} (hc : 0 < c) (hcD : c < D) :
    ∃ α, 0 < α ∧ α < 1 ∧ α + c*(1+α) < D := by
  obtain ⟨α,hα,hα'⟩ := exists_between
    (lt_min zero_lt_one (div_pos (sub_pos.mpr hcD) (by linarith : 0 < 1+c)))
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hα'
  refine ⟨α,hα,hu,?_⟩
  have he := (lt_div_iff₀ (by linarith : 0 < 1+c)).mp hv
  linarith

theorem cone_buffer {Z : X → X} {D a : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hcD : c < D) (ha : 0 < a) (ho : IsOpen O) (hs : cap b r ⊆ O)
    (hz : ContDiffOn ℝ ∞ Z O) (hid : ∀ x ∈ cap b r, Z x = point 0 (spacePart x))
    (hd : ∀ x ∈ cap b r, fderiv ℝ Z x = ContinuousLinearMap.id ℝ X) :
    ∃ δ > 0, δ < r / D ∧ cone b r D δ ⊆ O ∧
      ∀ x ∈ cone b r D δ, -(Z x 0) ∈ Icc 0 a ∧ ‖spacePart (Z x)‖ ≤ r-c*|Z x 0| ∧
        (x 0 < b → Z x 0 < 0) := by
  obtain ⟨α,hα,hα',hgap⟩ := speed_gap hc hcD
  obtain ⟨T,S,hT,hS,he⟩ := vertical_buffer hr hα ho hs hz hd
  have hD := hc.trans hcD
  obtain ⟨δ,hδ,hu⟩ := exists_between
    (lt_min (div_pos hr hD) (lt_min hT (div_pos ha (by positivity : 0 < 1+α))))
  obtain ⟨hδ',hδT,hδa⟩ := (and_congr_right (fun _ => lt_min_iff)).mp (lt_min_iff.mp hu)
  have inside (x) (hx : x ∈ cone b r D δ) :
      x 0 ∈ Icc (b-T) (b+T) ∧ spacePart x ∈ closedBall 0 r := by
    refine ⟨⟨by linarith [hx.1],by linarith [hx.2.1]⟩,mem_closedBall_zero_iff.mpr ?_⟩
    exact hx.2.2.le.trans (sub_le_self _ (mul_nonneg hD.le (sub_nonneg.mpr hx.2.1)))
  have cylinder (x) (hx : x ∈ cone b r D δ) := he _ (inside x hx).1 _
    (closedBall_subset_closedBall hS.le (inside x hx).2)
  refine ⟨δ,hδ,hδ',fun x hx => by simpa only [point_spacePart] using (cylinder x hx).1,?_⟩
  intro x hx
  have h₀ := (cylinder x hx).2
  rw [point_spacePart,hid _ (cap_point.mpr (inside x hx).2),spacePart_point] at h₀
  obtain ⟨ht,hv⟩ := displacement h₀
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2.1)] at ht hv
  have htime := sub_nonneg.mpr hx.2.1
  have hδa' := (lt_div_iff₀ (by positivity : 0 < 1+α)).mp hδa
  have he' : b - x 0 < δ := by linarith [hx.1]
  have hlow : -(1+α)*(b-x 0) ≤ Z x 0 := by linarith [(abs_le.mp ht).1]
  have hhigh : Z x 0 ≤ -(1-α)*(b-x 0) := by linarith [(abs_le.mp ht).2]
  have hn := hhigh.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr hα'.le)) htime)
  refine ⟨⟨neg_nonneg.mpr hn,?_⟩,?_,?_⟩
  · linarith [mul_lt_mul_of_pos_right he' (by positivity : 0 < 1+α)]
  · rw [abs_of_nonpos hn]
    have h₁ := norm_le_norm_sub_add (spacePart (Z x)) (spacePart x)
    linarith [hx.2.2,mul_le_mul_of_nonneg_right hgap.le htime,
      mul_le_mul_of_nonneg_left hlow hc.le]
  · intro h
    exact hhigh.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hα'))
      (sub_pos.mpr h))

end Curvature.Registration.Gauge
