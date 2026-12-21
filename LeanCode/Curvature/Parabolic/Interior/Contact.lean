import Curvature.Parabolic.Interior.Maximum
import Curvature.Parabolic.Interior.Localization
import Curvature.Parabolic.Interior.Combine
import Curvature.Parabolic.Interior.Cutoff

/-!
# The maximum of the localized ratio

The ratio is continuous on the compact cylinder and its
denominator is bounded below by η². At a positive maximum M
we apply the differential operator to the smooth difference
ψ⁴|DP|² − M q, whose value there is zero.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Interior.Test
open Graph (Plane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z : Event} {r R K η σ B : ℝ} {P : Event → E}
    {A : Event → RicciCoordinates.Mat 2} {V : Event → Plane} {ψ : Event → ℝ}
    (h : Test z R K η σ P A V) (hK : 1 ≤ K) (hB : 0 ≤ B)
    (c : Cutoff z r R B ψ) (hδ : σ*η ≤ threshold K B)

include h hK

theorem q_pos {x : Event} (hx : x ∈ Q z R) : 0 < q K η P x :=
  (sq_pos_of_pos h.pos).trans_le (h.q_bounds hK hx).1

include c in
theorem contact (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ y ∈ Q z R, ψ y^4 * ‖D P y‖^2 ≤ M * q K η P y) ∧
      ∃ x ∈ Q z R, ψ x^4 * ‖D P x‖^2 = M * q K η P x := by
  obtain ⟨U,ho,hs,hp,_⟩ := h.smooth
  let f := fun y => ψ y^4 * ‖D P y‖^2 / q K η P y
  have hc : ContinuousOn f (Q z R) :=
    (((fourth_smooth c.smooth).continuous.continuousOn).mul
      ((sq_smooth (D_smooth ho hp)).continuousOn.mono hs)).div
        ((q_smooth K η hp).continuousOn.mono hs) (fun _ hx => (h.q_pos hK hx).ne')
  have hn : (Q z R).Nonempty :=
      ⟨z,⟨sub_le_self _ (sq_nonneg _),le_rfl⟩,mem_closedBall_self hR⟩
  obtain ⟨x,hx,hm⟩ := (compact z R).exists_isMaxOn hn hc
  exact ⟨f x,div_nonneg (by positivity) (h.q_pos hK hx).le,
      fun y hy => (div_le_iff₀ (h.q_pos hK hy)).mp (hm hy),x,hx,
      (div_mul_cancel₀ _ (h.q_pos hK hx).ne').symm⟩

include hB c hδ

theorem at_contact {x : Event} {M : ℝ} (hM : 0 < M) (hx : x ∈ Q z R)
    (hm : ∀ y ∈ Q z R, ψ y^4 * ‖D P y‖^2 ≤ M * q K η P y)
    (he : ψ x^4 * ‖D P x‖^2 = M * q K η P x) : M ≤ rootCost K B ^ 2 := by
  obtain ⟨U,ho,hs,hp,_⟩ := h.smooth
  have ha := h.elliptic x hx
  have hψ := c.range x
  have hp₀ : 0 < ψ x := by
    refine lt_of_le_of_ne hψ.1 ?_
    intro hz
    rw [← hz,zero_pow (by decide : 4 ≠ 0),zero_mul] at he
    exact (mul_pos hM (h.q_pos hK hx)).ne' he.symm
  obtain ⟨ht,hy⟩ := c.active x hx hp₀
  let Y := sqLen (D P)
  let e := fourth ψ
  let w := fun y => e y * Y y - M * q K η P y
  have hu : ContDiffOn ℝ ∞ e U := (fourth_smooth c.smooth).contDiffOn
  have hv : ContDiffOn ℝ ∞ Y U := sq_smooth (D_smooth ho hp)
  have hq := q_smooth K η hp
  have hw : ContDiffOn ℝ ∞ w U := (hu.mul hv).sub (contDiffOn_const.mul hq)
  have hw' : ∀ y ∈ Q z R, w y ≤ w x :=
    fun y hy => (sub_nonpos.mpr (hm y hy)).trans_eq (sub_eq_zero.mpr he).symm
  have hi := maximum ho hw hs hx ht hy hw' ha V
  unfold w at hi
  rw [L_sub A V ho (hu.mul hv) (contDiffOn_const.mul hq) (hs hx),
    L_scale A V ho hq (hs hx),L_mul A V ho hu hv (hs hx)] at hi
  have hs₀ : 0 ≤ σ := h.flag.elim (fun h₀ => h₀.ge) (fun h₁ => zero_le_one.trans h₁.ge)
  have he' := (L_fourth ha V c.smooth).trans
    (mul_le_mul_of_nonneg_left (cutoff_L ha hK hB (h.drift x hx) (norm_nonneg _)
      (c.time x) (c.first x) (c.second x)) (by positivity))
  have hd := cutoff_cross ha c.smooth hψ.1 (c.first x)
    (((D_smooth ho hp).contDiffAt (ho.mem_nhds (hs hx))).differentiableAt (by simp))
  obtain ⟨hq₁,hq₂⟩ := h.q_bounds hK hx
  exact maximum_ratio hK hB h.pos h.small (mul_nonneg hs₀ h.pos.le) hδ hψ
    (norm_nonneg _) hM.le hq₁ hq₂ he
    (collect hK hB hs₀ hψ (norm_nonneg _) hM.le hq₁ he
      (h.Lq hx) (h.LY hK hx) he' hd hi)

end Curvature.Parabolic.Interior.Test
