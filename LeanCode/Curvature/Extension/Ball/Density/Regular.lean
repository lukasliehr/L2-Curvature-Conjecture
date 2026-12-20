import Curvature.Extension.Ball.Density.Lp

/-!
# First-order matching for the two reflections

The maps themselves satisfy `3 P₁ - 2 P₂ = id` off the centre. This
proves matching of the full differential on the inner sphere as soon as
both reflected points agree with the base point.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Domain d → E} {c x : Domain d} {R : ℝ}

theorem P_smooth (j R : ℝ) (hx : x - c ≠ 0) : ContDiffAt ℝ ∞ (P j c R) x := by
  have ha : ContDiffAt ℝ ∞ (fun x => x - c) x := contDiffAt_id.sub contDiffAt_const
  have hr := ha.norm ℝ hx
  exact contDiffAt_const.add ((contDiffAt_const.sub
    (contDiffAt_const.mul (hr.sub contDiffAt_const))).smul
    ((hr.inv (norm_ne_zero_iff.mpr hx)).smul ha))

theorem P_boundary (hR : 0 < R) (hx : ‖x - c‖ = R) (j : ℝ) : P j c R x = x := by
  rw [P, hx, sub_self, mul_zero, sub_zero, smul_inv_smul₀ hR.ne', add_sub_cancel]

theorem P_identity (R : ℝ) (hx : x - c ≠ 0) :
    (3:ℝ) • P 1 c R x - (2:ℝ) • P 2 c R x = x := by
  rw [P, P, smul_add, smul_add, smul_smul, smul_smul]
  calc
    _ = c + ‖x-c‖ • ‖x-c‖⁻¹ • (x-c) := by module
    _ = x := by rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hx), add_sub_cancel]

theorem P_deriv_identity (R : ℝ) (hx : x - c ≠ 0) :
    (3:ℝ) • fderiv ℝ (P 1 c R) x - (2:ℝ) • fderiv ℝ (P 2 c R) x =
      ContinuousLinearMap.id ℝ (Domain d) := by
  have h (j : ℝ) := ((P_smooth j R hx).differentiableAt (by simp)).hasFDerivAt
  have hd := ((h 1).const_smul (3:ℝ)).sub ((h 2).const_smul (2:ℝ))
  have he : id =ᶠ[𝓝 x] (3:ℝ) • P 1 c R - (2:ℝ) • P 2 c R := by
    filter_upwards [(continuous_id.sub continuous_const).continuousAt
      (isOpen_ne.mem_nhds hx)] with y hy
    exact (P_identity R hy).symm
  exact (hd.congr_of_eventuallyEq he).unique (hasFDerivAt_id _)

/-- The hypothesis only specifies jets on a neighbourhood of the ball. -/
def SmoothAtBall (f : Domain d → E) (c : Domain d) (R : ℝ) : Prop :=
  ∀ x ∈ closedBall c R, ContDiffAt ℝ ∞ f x

theorem SmoothAtBall.of_neighbourhood {U : Set (Domain d)} (ho : IsOpen U)
    (hu : closedBall c R ⊆ U) (hf : ContDiffOn ℝ ∞ f U) : SmoothAtBall f c R :=
  fun _ hx => hf.contDiffAt (ho.mem_nhds (hu hx))

namespace Cutoff

variable (χ : Cutoff d) (hR : 0 < R) (hf : SmoothAtBall f c R)

include hR in
theorem outside_boundary (f : Domain d → E) (hx : ‖x-c‖ = R) :
    χ.outside c R f x = f x := by
  have hm := mem_closedBall_iff_norm.mpr hx.le
  rw [outside, (χ.scaled_one hR hm).eq_of_nhds, one_smul,
    P_boundary hR hx, P_boundary hR hx]
  module

include hR hf in
theorem outside_smooth (hx : R ≤ ‖x-c‖) : ContDiffAt ℝ ∞ (χ.outside c R f) x := by
  rcases lt_or_ge ‖x-c‖ (5*R/4) with h|h
  · have hn := norm_pos_iff.mp (hR.trans_le hx)
    have hP (j : ℝ) (hj : 1 ≤ j) (hj' : j ≤ 2) : P j c R x ∈ closedBall c R := by
      rcases hx.eq_or_lt with he|hl
      · rw [P_boundary hR he.symm]
        exact mem_closedBall_iff_norm.mpr he.ge
      · exact ball_subset_closedBall (P_mem hR hj hj' ⟨hl, h⟩)
    exact (χ.scaled_smooth c R).contDiffAt.smul
      ((((hf _ (hP 1 le_rfl (by norm_num))).comp x (P_smooth 1 R hn)).const_smul (3:ℝ)).sub
        (((hf _ (hP 2 (by norm_num) le_rfl)).comp x (P_smooth 2 R hn)).const_smul (2:ℝ)))
  · exact contDiffAt_const.congr_of_eventuallyEq (χ.outside_zero hR f h)

include hR hf in
theorem outside_deriv_boundary (hx : ‖x-c‖ = R) :
    fderiv ℝ (χ.outside c R f) x = fderiv ℝ f x := by
  have hm := mem_closedBall_iff_norm.mpr hx.le
  have hn := norm_pos_iff.mp (hR.trans_le hx.ge)
  have ho : χ.outside c R f =ᶠ[𝓝 x] (3:ℝ) • (f ∘ P 1 c R) - (2:ℝ) • (f ∘ P 2 c R) := by
    filter_upwards [χ.scaled_one hR hm] with y hy
    rw [outside, hy, one_smul]
    rfl
  have h (j : ℝ) : HasFDerivAt (f ∘ P j c R)
      ((fderiv ℝ f x).comp (fderiv ℝ (P j c R) x)) x := by
    apply HasFDerivAt.comp x _ (((P_smooth j R hn).differentiableAt (by simp)).hasFDerivAt)
    rw [P_boundary hR hx]
    exact ((hf _ hm).differentiableAt (by simp)).hasFDerivAt
  rw [ho.fderiv_eq, (((h 1).const_smul (3:ℝ)).sub ((h 2).const_smul (2:ℝ))).fderiv,
    ← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_smul,
    ← ContinuousLinearMap.comp_sub, P_deriv_identity R hn, ContinuousLinearMap.comp_id]

include hR hf in
theorem extend_hasFDeriv (x : Domain d) :
    HasFDerivAt (χ.extend c R f)
      (if ‖x-c‖ ≤ R then fderiv ℝ f x else fderiv ℝ (χ.outside c R f) x) x := by
  have hc : Continuous (fun x : Domain d => ‖x-c‖) := by fun_prop
  rcases lt_trichotomy ‖x-c‖ R with hx|hx|hx
  · rw [if_pos hx.le]
    apply ((hf x (mem_closedBall_iff_norm.mpr hx.le)).differentiableAt
      (by simp)).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact if_pos (show ‖y-c‖ < R from hy).le
  · have h₁ := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp
      ((hf x (mem_closedBall_iff_norm.mpr hx.le)).differentiableAt (by simp)).hasFDerivAt)
    have h₂ := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp
      ((χ.outside_smooth hR hf hx.ge).differentiableAt (by simp)).hasFDerivAt)
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff, if_pos hx.le]
    intro a ha
    filter_upwards [h₁ ha, h₂ ha] with y hy hy'
    simp only [extend, if_pos hx.le]
    split
    · exact hy
    · rw [← χ.outside_boundary hR f hx, ← χ.outside_deriv_boundary hR hf hx]
      exact hy'
  · rw [if_neg hx.not_ge]
    apply ((χ.outside_smooth hR hf hx.le).differentiableAt
      (by simp)).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact if_neg (show R < ‖y-c‖ from hy).not_ge

include hR hf in
theorem extend_C1 : ContDiff ℝ 1 (χ.extend c R f) := by
  classical
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (χ.extend_hasFDeriv hR hf x).differentiableAt, ?_⟩
  have he : fderiv ℝ (χ.extend c R f) = (closedBall c R).piecewise
      (fderiv ℝ f) (fderiv ℝ (χ.outside c R f)) := by
    funext x
    rw [(χ.extend_hasFDeriv hR hf x).fderiv]
    simp only [piecewise, mem_closedBall_iff_norm]
  rw [he]
  refine continuous_piecewise ?_ ?_ ?_
  · rw [frontier_closedBall c hR.ne']
    intro y hy
    exact (χ.outside_deriv_boundary hR hf (by simpa [mem_sphere, dist_eq_norm] using hy)).symm
  · rw [isClosed_closedBall.closure_eq]
    exact fun y hy => ((hf y hy).continuousAt_fderiv (by simp)).continuousWithinAt
  · have hs : closure (closedBall c R)ᶜ ⊆ {y | R ≤ ‖y-c‖} :=
      closure_minimal (fun y hy => (not_le.mp (mt mem_closedBall_iff_norm.mpr hy)).le)
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    exact fun y hy => ((χ.outside_smooth hR hf (hs hy)).continuousAt_fderiv
      (by simp)).continuousWithinAt

end Cutoff
end Curvature.Extension.Ball.Density
