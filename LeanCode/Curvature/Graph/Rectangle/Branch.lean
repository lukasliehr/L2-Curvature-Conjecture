import Curvature.Graph.Rectangle.Basic

/-!
# The branch on the uniform time interval

For `st:graph-b:abstract`, first use the unknown derivative on each
closed ball and then vary the clock in the original equation. The
closed-ball fixed point belongs to its interior by strict time control.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology NNReal
noncomputable section

namespace Curvature.Graph.Rectangle.Data
open Hilbert.ImplicitBall (step fixed_iff horizontal_derivative vertical_derivative)

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a ρ C t s : ℝ} {u w : E} {F : Domain E → Y} {J : E ≃L[ℝ] Y}
    (h : Data a ρ C F J)

include h

theorem contraction (ht : |t| < width a ρ C)
    (hu : ‖u‖ ≤ radius ρ C) (hw : ‖w‖ ≤ radius ρ C) :
    ‖step F J t u - step F J t w‖ ≤ (1/2:ℝ) * ‖u-w‖ := by
  refine Background.mean_value (convex_closedBall (0:E) (radius ρ C))
    (L := fun v => ContinuousLinearMap.id ℝ E - J.symm.toContinuousLinearMap.comp (Dy F t v))
    (f := step F J t) ?_ ?_ (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hu)
  · intro v hv
    have hd := h.diff_at ht (mem_closedBall_zero_iff.mp hv)
    exact ((hasFDerivAt_id (𝕜 := ℝ) v).sub (J.symm.toContinuousLinearMap.hasFDerivAt.comp v
      (hd.hasFDerivAt.comp v (vertical_derivative t v)))).hasFDerivWithinAt
  · intro v hv
    have he : ContinuousLinearMap.id ℝ E - J.symm.toContinuousLinearMap.comp (Dy F t v) =
        -(J.symm.toContinuousLinearMap.comp (Dy F t v - J.toContinuousLinearMap)) := by
      ext x
      simp
    rw [he,norm_neg]
    exact h.unknown_bound ht (mem_closedBall_zero_iff.mp hv)

theorem shift (ht : |t| < width a ρ C) (hs : |s| < width a ρ C)
    (hu : ‖u‖ ≤ radius ρ C) :
    ‖step F J t u - step F J s u‖ ≤ C^2 * |t-s| := by
  have hh : ‖F (pair t u) - F (pair s u)‖ ≤ C * ‖t-s‖ := by
    refine Background.mean_value (convex_ball (0:ℝ) (width a ρ C))
      (f := fun r => F (pair r u)) (L := fun r => Dx F r u) ?_ ?_
      (by simpa [mem_ball,Real.norm_eq_abs] using hs)
      (by simpa [mem_ball,Real.norm_eq_abs] using ht)
    · intro r hr
      have hh : |r| < width a ρ C := by simpa [mem_ball,Real.norm_eq_abs] using hr
      exact ((h.diff_at hh hu).hasFDerivAt.comp r (horizontal_derivative r u)).hasFDerivWithinAt
    · exact fun r hr => h.clock_bound (by simpa [mem_ball,Real.norm_eq_abs] using hr) hu
  rw [step,step,sub_sub_sub_cancel_left,norm_sub_rev,← map_sub,sq,mul_assoc]
  rw [Real.norm_eq_abs] at hh
  exact (J.symm.toContinuousLinearMap.le_of_opNorm_le h.inverse _).trans
    (mul_le_mul_of_nonneg_left hh h.positive.le)

theorem zero_mem : |(0:ℝ)| < width a ρ C := by simpa using h.width_positive

theorem centre (ht : |t| < width a ρ C) :
    ‖step F J t 0‖ < radius ρ C/2 := by
  have h₀ : ‖(0:E)‖ ≤ radius ρ C := by simpa using h.radius_positive.le
  have he : step F J 0 0 = 0 := fixed_iff.mpr h.zero
  have hh := h.shift ht h.zero_mem h₀
  rw [he,sub_zero,sub_zero] at hh
  linarith [clock_lt h.one ht]

theorem maps (ht : |t| < width a ρ C) :
    MapsTo (step F J t) (closedBall 0 (radius ρ C)) (ball 0 (radius ρ C)) := by
  intro u hu
  have hh := h.contraction ht (mem_closedBall_zero_iff.mp hu)
    (show ‖(0:E)‖ ≤ radius ρ C by simpa using h.radius_positive.le)
  rw [sub_zero] at hh
  rw [mem_ball_zero_iff]
  have h₀ := h.centre ht
  have he := norm_sub_norm_le (step F J t u) (step F J t 0)
  linarith [mem_closedBall_zero_iff.mp hu]

variable [CompleteSpace E]

theorem unique_root (ht : |t| < width a ρ C) :
    ∃! v, ‖v‖ ≤ radius ρ C ∧ F (pair t v) = 0 := by
  let B := closedBall (0:E) (radius ρ C)
  let T : B → B := fun x => ⟨step F J t x,ball_subset_closedBall (h.maps ht x.property)⟩
  let q : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hl : LipschitzWith q T := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist (step F J t x) (step F J t y) ≤ (1/2:ℝ) * dist (x:E) y
    rw [dist_eq_norm,dist_eq_norm]
    exact h.contraction ht (mem_closedBall_zero_iff.mp x.property) (mem_closedBall_zero_iff.mp y.property)
  obtain ⟨v,hv,hu,_⟩ := Hilbert.contraction isClosed_closedBall
    ⟨0,mem_closedBall_self h.radius_positive.le⟩ (show q < 1 by change (1/2:ℝ) < 1; norm_num) hl
  refine ⟨v,⟨mem_closedBall_zero_iff.mp v.property,fixed_iff.mp (congrArg Subtype.val hv)⟩,?_⟩
  rintro y ⟨hy,hfy⟩
  exact congrArg Subtype.val (hu ⟨y,mem_closedBall_zero_iff.mpr hy⟩
    (Subtype.ext (fixed_iff.mpr hfy)))

/-- Total representative, with zero used outside the prescribed window. -/
def branch (h : Data a ρ C F J) (t : ℝ) : E :=
  if ht : |t| < width a ρ C then (h.unique_root ht).exists.choose else 0

theorem spec (ht : |t| < width a ρ C) :
    ‖h.branch t‖ ≤ radius ρ C ∧ F (pair t (h.branch t)) = 0 := by
  rw [branch,dif_pos ht]
  exact (h.unique_root ht).exists.choose_spec

theorem root (ht : |t| < width a ρ C) : F (pair t (h.branch t)) = 0 :=
  (h.spec ht).2

theorem unique (ht : |t| < width a ρ C) (hu : ‖u‖ ≤ radius ρ C)
    (hf : F (pair t u) = 0) : u = h.branch t :=
  (h.unique_root ht).unique ⟨hu,hf⟩ (h.spec ht)

theorem vanish : h.branch 0 = 0 :=
  (h.unique h.zero_mem (by simpa using h.radius_positive.le) h.zero).symm

theorem lipschitz (ht : |t| < width a ρ C) (hs : |s| < width a ρ C) :
    ‖h.branch t - h.branch s‖ ≤ 2*C^2 * |t-s| := by
  have h₁ := h.contraction ht (h.spec ht).1 (h.spec hs).1
  have h₂ := h.shift ht hs (h.spec hs).1
  have hh := norm_sub_le (step F J t (h.branch t) - step F J t (h.branch s))
    (step F J s (h.branch s) - step F J t (h.branch s))
  rw [fixed_iff.mpr (h.root ht),fixed_iff.mpr (h.root hs),sub_sub_sub_cancel_right,
    norm_sub_rev (h.branch s)] at hh
  rw [fixed_iff.mpr (h.root ht)] at h₁
  rw [fixed_iff.mpr (h.root hs)] at h₂
  linarith

theorem small (ht : |t| < width a ρ C) : ‖h.branch t‖ ≤ 2*C^2 * |t| := by
  simpa only [h.vanish,sub_zero] using h.lipschitz ht h.zero_mem

theorem interior (ht : |t| < width a ρ C) : ‖h.branch t‖ < radius ρ C :=
  (h.small ht).trans_lt (clock_lt h.one ht)

theorem continuous : ContinuousOn h.branch (Ioo (-(width a ρ C)) (width a ρ C)) := by
  suffices hh : LipschitzOnWith (2*C^2).toNNReal h.branch
      (Ioo (-(width a ρ C)) (width a ρ C)) from hh.continuousOn
  refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
  rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
  exact (h.lipschitz (abs_lt.mpr ht) (abs_lt.mpr hs)).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))

theorem invertible (ht : |t| < width a ρ C) :
    (Dy F t (h.branch t)).IsInvertible ∧ ‖(Dy F t (h.branch t)).inverse‖ ≤ 2*C :=
  h.unknown_inverse ht (h.spec ht).1

end Curvature.Graph.Rectangle.Data
