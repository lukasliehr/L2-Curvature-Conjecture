import Curvature.Harmonic.Finish.Coefficient.Gradient

/-!
# A common L² majorant for the cutoff coefficient

In `st:fd019-3:coefficient` the only quadratic size needed is the
square of the gradient. The support restriction is imposed separately
on each of the three arrays.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish
open Extension.Ball.Density
open RicciCoordinates (Mat)

namespace Coefficient

def majorant (g : X → Mat 3) (x : X) :=
  ‖g x - 1‖ + ‖D₁ g x‖ + (‖D₂ g x‖ + ‖D₁ g x‖^2)

def majorantFactor := 3 + fourFactor^2

theorem majorantFactor_pos : 0 < majorantFactor := by
  unfold majorantFactor
  positivity

theorem majorant_le (g : X → Mat 3) (x : X) :
    ‖g x - 1‖ ≤ majorant g x ∧ ‖D₁ g x‖ ≤ majorant g x ∧
    ‖D₂ g x‖ + ‖D₁ g x‖^2 ≤ majorant g x := by
  have ha := add_nonneg (norm_nonneg (D₂ g x)) (sq_nonneg ‖D₁ g x‖)
  exact ⟨le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) ha,
    le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _)) ha,
    le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))⟩

theorem majorant_two {g : X → Mat 3} (hs : ContDiffOn ℝ ∞ g (ball 0 4))
    (hb : beta g ≤ ENNReal.ofReal (1 / 4)) :
    eLpNorm (majorant g) 2 (volume.restrict (ball 0 (15/4))) ≤
      ENNReal.ofReal majorantFactor * beta g := by
  let V := ball (0 : X) (15/4)
  have hc : ContDiffOn ℝ ∞ g V := hs.mono (ball_subset_ball (by norm_num))
  have hv : ContinuousOn (g - 1) V := hc.continuousOn.sub continuousOn_const
  have hg : ContinuousOn (D₁ g) V := fun _ hx =>
    (continuousAt_D₁ (hc.contDiffAt (isOpen_ball.mem_nhds hx))).continuousWithinAt
  have ht : ContinuousOn (D₂ g) V := fun _ hx =>
    (continuousAt_D₂ (hc.contDiffAt (isOpen_ball.mem_nhds hx))).continuousWithinAt
  have h₀ := hv.norm.aestronglyMeasurable (μ := volume) measurableSet_ball
  have h₁ := hg.norm.aestronglyMeasurable (μ := volume) measurableSet_ball
  have h₂ := ht.norm.aestronglyMeasurable (μ := volume) measurableSet_ball
  have h₃ := (hg.norm.pow 2).aestronglyMeasurable (μ := volume) measurableSet_ball
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have h := (eLpNorm_add_le (h₀.add h₁) (h₂.add h₃) hp).trans
    (add_le_add (eLpNorm_add_le h₀ h₁ hp) (eLpNorm_add_le h₂ h₃ hp))
  rw [eLpNorm_norm, eLpNorm_norm, eLpNorm_norm] at h
  obtain ⟨ha,hc',hd⟩ := first_bounds (by norm_num : (15/4:ℝ) ≤ 4) g
  refine h.trans ((add_le_add (add_le_add ha hc')
    (add_le_add hd (gradient_square_four hs hb))).trans_eq ?_)
  rw [majorantFactor, ENNReal.ofReal_add (by norm_num) (sq_nonneg _), ENNReal.ofReal_ofNat]
  ring

private theorem restrict_bound {F : Type*} [NormedAddCommGroup F] {V : Set X}
    {M : ℝ} {W : X → ℝ} (hV : MeasurableSet V) (hM : 0 ≤ M) (u : X → F)
    (hu : ∀ x ∉ V, u x = 0) (hb : ∀ x ∈ V, ‖u x‖ ≤ M * W x) :
    eLpNorm u 2 volume ≤ ENNReal.ofReal M * eLpNorm W 2 (volume.restrict V) := by
  have he : Function.support u ⊆ V := Function.support_subset_iff'.mpr hu
  rw [← eLpNorm_restrict_eq_of_support_subset he]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
  filter_upwards [ae_restrict_mem hV] with x hx
  exact (hb x hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hM)

theorem h2_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : X → E} {W : X → ℝ} {M : ℝ} {V : Set X}
    (hV : MeasurableSet V) (hs : tsupport v ⊆ V) (hM : 0 ≤ M)
    (hp : ∀ x ∈ V,
      ‖v x‖ ≤ M * W x ∧ ‖D₁ v x‖ ≤ M * W x ∧ ‖D₂ v x‖ ≤ M * W x) :
    h2 univ v ≤ ENNReal.ofReal (3 * M) * eLpNorm W 2 (volume.restrict V) := by
  have hz (x : X) (hx : x ∉ V) : v =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
  refine (h2_le_sum _ _).trans ?_
  rw [Measure.restrict_univ]
  refine (add_le_add (add_le_add
    (restrict_bound (W := W) hV hM v (fun x hx => (hz x hx).eq_of_nhds) (fun x hx => (hp x hx).1))
    (restrict_bound (W := W) hV hM (D₁ v) (fun x hx => D₁_zero (hz x hx)) (fun x hx => (hp x hx).2.1)))
    (restrict_bound (W := W) hV hM (D₂ v) (fun x hx => D₂_zero (hz x hx)) (fun x hx => (hp x hx).2.2))).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_ofNat]
  ring

end Coefficient
end Curvature.Harmonic.Finish
