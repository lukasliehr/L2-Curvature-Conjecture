import Curvature.Restart.WeightedData.Continuity.Tail

/-!
# Strong convergence from a transported tail estimate

For Step 4 of `st:fd204-2:weighted-data`, first fix a tail radius
at the limiting time. Only after fixing it use the continuity on
that compact shell and the uniform bound on the tail increment.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior.Continuity

variable {a R L : ℝ} {D W V : X → ℝ}

theorem split (a L : ℝ) (D : X → ℝ) :
    outer a D ≤ (∫⁻ x in shell a L, ENNReal.ofReal (D x)) + outer L D := by
  refine le_trans (lintegral_mono_set ?_) (lintegral_union_le _ (shell a L) (exterior L))
  intro x hx
  rcases le_or_gt ‖x‖ L with h|h
  · exact .inl ⟨le_of_lt (show a < ‖x‖ from hx),h⟩
  · exact .inr h

theorem difference_tail (hc : ContinuousOn W (exterior a))
    (h : ∀ x ∈ exterior a, D x ≤ 2 * (W x + V x)) :
    outer a D ≤ 2 * (outer a W + outer a V) := by
  have hm := (hc.aestronglyMeasurable (μ := volume) (exterior a).isOpen.measurableSet).aemeasurable.ennreal_ofReal
  rw [outer,outer,outer,← lintegral_add_left' hm,← lintegral_const_mul' _ _ (by norm_num)]
  refine setLIntegral_mono' (exterior a).isOpen.measurableSet fun x hx => ?_
  refine (ENNReal.ofReal_le_ofReal (h x hx)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right ENNReal.ofReal_add_le _

theorem strong {J : Set ℝ} {s : ℝ} (hs : s ∈ J) (hR : R < a)
    {w d : ℝ → X → ℝ} {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hw : ∀ t ∈ J, ContinuousOn (w t) (exterior a)) (hi : outer a (w s) < ⊤)
    (hc : ContinuousOn (Function.uncurry d) (J ×ˢ (exterior R : Set X)))
    (hn : ∀ t ∈ J, ∀ x ∈ exterior R, 0 ≤ d t x)
    (hz : ∀ x ∈ exterior R, d s x = 0)
    (hd : ∀ t ∈ J, ∀ x ∈ exterior a, d t x ≤ 2*(w t x + w s x))
    (ht : ∀ L > a, ∀ t ∈ J, outer (2*L) (w t) ≤
      A * outer L (w s) + B * ENNReal.ofReal |t-s|) :
    Tendsto (fun t => outer a (d t)) (𝓝[J] s) (𝓝 0) := by
  have hlim := outer_zero (hw s hs) hi
  have hl := ENNReal.Tendsto.const_mul (a := 2)
    ((ENNReal.Tendsto.const_mul hlim (.inr hA)).add hlim) (.inr (by norm_num))
  rw [mul_zero,add_zero,mul_zero] at hl
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨L,⟨hL,hp⟩,hε'⟩ :=
    (((eventually_gt_atTop a).and (eventually_gt_atTop (0:ℝ))).and
      (hl.eventually (gt_mem_nhds hε))).exists
  have hh : shell a (2*L) ⊆ exterior R := fun _ hx => hR.trans_le hx.1
  have hk := shell_limit hs (hc.mono (show J ×ˢ shell a (2*L) ⊆ _ from fun _ hx => ⟨hx.1,hh hx.2⟩))
    (fun t ht x hx => hn t ht x (hh hx)) (fun x hx => hz x (hh hx))
  have hs' : Tendsto (fun t => ENNReal.ofReal |t-s|) (𝓝[J] s) (𝓝 0) := by
    have tid : Tendsto (fun t : ℝ => t) (𝓝[J] s) (𝓝 s) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [sub_self,abs_zero,ENNReal.ofReal_zero] using!
      ENNReal.tendsto_ofReal (tid.sub_const s).abs
  have h₁ := ENNReal.Tendsto.const_mul hs' (.inr hB)
  have h₂ := hk.add (ENNReal.Tendsto.const_mul (a := 2)
    (((tendsto_const_nhds (x := A * outer L (w s))).add h₁).add
      (tendsto_const_nhds (x := outer L (w s)))) (.inr (by norm_num)))
  rw [mul_zero,add_zero,zero_add] at h₂
  filter_upwards [self_mem_nhdsWithin,h₂.eventually (gt_mem_nhds hε')] with t hJ he
  have hsub : (exterior (2*L) : Set X) ⊆ exterior a := fun _ hx =>
    (by linarith : a < 2*L).trans hx
  have hd' := difference_tail ((hw t hJ).mono hsub) (fun x hx => hd t hJ x (hsub hx))
  refine (split a (2*L) (d t)).trans ((add_le_add le_rfl (hd'.trans ?_)).trans he.le)
  exact mul_le_mul_right (add_le_add (ht L hL t hJ) (outer_mono (by linarith : L ≤ 2*L) _)) _

end Curvature.Restart.Exterior.Continuity
