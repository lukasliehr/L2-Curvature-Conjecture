import Curvature.Optical.FixedFace.Current.LeafVolume

/-!
# The null lapse of comparable slice maps

For `st:first-optical:fixed-ordinary:energy`. The slice maps straighten U, so the unit normal has
first coordinate `b⁻¹` and pairs to b with the first coordinate vector. Comparability with the
Euclidean metric therefore gives `K^{-1/2} ≤ b ≤ K^{1/2}` on the whole slab, both caps included.
-/

open Set
open scoped ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open Bel (ChartPoint ChartSpace)
open Cylinder (Base)
open Heat.Plane (X)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) {z : ChartPoint}

private theorem b_chart {t : ℝ} (ht : t ∈ Icc 0 S) (w : ℝ × X) :
    K⁻¹ ≤ b B C.U (t,C.Φ t w) ^ 2 ∧ b B C.U (t,C.Φ t w) ^ 2 ≤ K := by
  have hz : (t,C.Φ t w) ∈ Lapse.slab S := ⟨ht,mem_univ _⟩
  have hK : 0 < K := zero_lt_one.trans_le C.one_le
  have hb := C.b_pos hz
  have hV := C.V_unit hz
  have hp (u : Base) : B.g (t,C.Φ t w) (V B C.U (t,C.Φ t w)) (fderiv ℝ (C.Φ t) w u) =
      b B C.U (t,C.Φ t w) * u.1 :=
    (C.V_pair hz _).trans (congrArg (_ * ·) (C.level_deriv ht w u))
  constructor
  · have hν := hp (C.leafNormal t w)
    have hc := (C.comparable t ht w (C.leafNormal t w)).1
    have hn : fderiv ℝ (C.Φ t) w (C.leafNormal t w) = V B C.U (t,C.Φ t w) := C.push_normal w
    rw [hn] at hν hc
    rw [hV] at hν hc
    rw [inv_mul_le_iff₀ hK,mul_one] at hc
    have h₁ : (C.leafNormal t w).1 ^ 2 ≤ K := (le_add_of_nonneg_right (sq_nonneg _)).trans hc
    rw [inv_le_iff_one_le_mul₀ hK]
    calc (1:ℝ) = b B C.U (t,C.Φ t w) ^ 2 * (C.leafNormal t w).1 ^ 2 := by
          rw [← mul_pow,← hν,one_pow]
      _ ≤ b B C.U (t,C.Φ t w) ^ 2 * K := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  · have hu := hp (1,0)
    have hc := (C.comparable t ht w (1,0)).2
    rw [mul_one] at hu
    simp only [one_pow,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,
      mul_one] at hc
    refine le_trans ?_ hc
    have h := B.nonneg hz (fderiv ℝ (C.Φ t) w (1,0) -
      b B C.U (t,C.Φ t w) • V B C.U (t,C.Φ t w))
    have hs := B.symmetric _ hz (fderiv ℝ (C.Φ t) w (1,0)) (V B C.U (t,C.Φ t w))
    simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hs,hu,hV] at h
    linarith only [h]

theorem b_square (hz : z ∈ Lapse.slab S) : K⁻¹ ≤ b B C.U z ^ 2 ∧ b B C.U z ^ 2 ≤ K := by
  have h := C.b_chart hz.1 ((C.Φ z.1).symm z.2)
  rwa [Diffeomorph.apply_symm_apply] at h

/-- The null lapse lies between `K^{-1/2}` and `K^{1/2}`. -/
theorem b_bounds (hz : z ∈ Lapse.slab S) : (√K)⁻¹ ≤ b B C.U z ∧ b B C.U z ≤ √K := by
  have hb := (C.b_pos hz).le
  obtain ⟨h₁,h₂⟩ := C.b_square hz
  rw [← Real.sqrt_inv]
  exact ⟨Real.sqrt_le_iff.mpr ⟨hb,h₁⟩,Real.le_sqrt_of_sq_le h₂⟩

end Curvature.Optical.FixedFace.Charts
