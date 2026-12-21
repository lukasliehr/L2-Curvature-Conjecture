import Curvature.Registration.Gauge.Buffer.Domain

/-!
# Displacement along a vertical segment

For `st:registration:gauge-uniqueness`, shrink to a common cylinder
where the derivative in the time direction is close to the time axis.
The mean-value bound then controls both the time and spatial errors.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.Gauge
open Einstein
open Sobolev (axis Domain)

variable {b r C c : ℝ} {O : Set X}

theorem vertical_buffer {Z : X → X} {α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (ho : IsOpen O) (hs : cap b r ⊆ O) (hz : ContDiffOn ℝ ∞ Z O)
    (hd : ∀ x ∈ cap b r, fderiv ℝ Z x = ContinuousLinearMap.id ℝ X) :
    ∃ T R : ℝ, 0 < T ∧ r < R ∧
      ∀ t ∈ Icc (b-T) (b+T), ∀ y ∈ closedBall 0 R,
        point t y ∈ O ∧
        ‖Z (point t y) - Z (point b y) - (t-b) • axis 0‖ ≤ α * |t-b| := by
  let e : X := axis 0
  let f := fun x => fderiv ℝ Z x e - e
  have hc : ContinuousOn f O :=
    ((hz.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const).sub
      continuousOn_const
  have hw : cap b r ⊆ O ∩ f ⁻¹' ball 0 α := by
    intro x hx
    refine ⟨hs hx,?_⟩
    simp [f,hd x hx,hα]
  obtain ⟨T,R,hT,hR,hm⟩ := cylinder_buffer hr
    (hc.isOpen_inter_preimage ho isOpen_ball) hw
  refine ⟨T,R,hT,hR,?_⟩
  intro t ht y hy
  let H := fun s => Z (point s y) - s • e
  have hh (s) (hu : s ∈ Icc (b-T) (b+T)) :
      HasDerivWithinAt H (f (point s y)) (Icc (b-T) (b+T)) s := by
    have hc : HasDerivAt (fun r => point r y) e s := by
      rw [show e = _ from spacetime_time.symm]
      exact spacetime.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))
    have hg := ((hz.contDiffAt (ho.mem_nhds (hm s hu y hy).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s hc
    have hi := (hasDerivAt_id' s).smul_const e
    rw [one_smul] at hi
    exact (hg.sub hi).hasDerivWithinAt
  have hb (s) (hu : s ∈ Icc (b-T) (b+T)) : ‖f (point s y)‖ ≤ α :=
    (mem_ball_zero_iff.mp (hm s hu y hy).2).le
  have he := (convex_Icc (b-T) (b+T)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun s => f (point s y)) hh hb (show b ∈ Icc (b-T) (b+T) by constructor <;> linarith) ht
  refine ⟨(hm t ht y hy).1,?_⟩
  rw [show Z (point t y) - Z (point b y) - (t-b) • axis 0 = H t - H b by
    unfold H e; rw [sub_smul,sub_sub_sub_comm],← Real.norm_eq_abs]
  exact he

theorem spacePart_bound (w : X) : ‖spacePart w‖ ≤ ‖w‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ (n := 3)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem displacement {v : X} {y : Domain 3} {s t τ : ℝ}
    (h : ‖v - point s y - t • axis 0‖ ≤ τ) :
    |v 0 - s - t| ≤ τ ∧ ‖spacePart v - y‖ ≤ τ := by
  let w := v - point s y - t • (axis 0 : X)
  have he : w 0 = v 0 - s - t := by simp [w,axis]
  have hs : spacePart w = spacePart v - y := by
    ext i
    change w i.succ = v i.succ - y i
    simp [w,axis]
  constructor
  · rw [← he,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le w 0).trans h
  · rw [← hs]
    exact (spacePart_bound w).trans h

end Curvature.Registration.Gauge
