import Curvature.Analysis.CompactParameter
import Curvature.Wave.CompactPartial
import Curvature.Wave.Weighted.Strip

/-!
# Differentiating weighted fields and integrating spatial derivatives

Proposition 18.8, `sc:wave:finite-propagation`, part04.tex lines 535–539.
For the time derivative we use a single fixed compact ball on the prefix.
For the spatial derivatives we integrate on the whole space.
-/

open MeasureTheory Metric Set

noncomputable section

namespace Curvature.Wave

variable {d : ℕ} {T R v t₁ s : ℝ} {D : Set (Point d)} {x₀ : Eucl d}
  {f : Point d → ℝ} (n : ℕ)

private theorem outside_ball {x : Eucl d} (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hx : x ∉ closedBall x₀ R) : R - v * s ≤ ‖x - x₀‖ := by
  rw [mem_closedBall, dist_eq_norm, not_le] at hx
  exact (sub_le_self R (mul_nonneg hv hs)).trans hx.le

theorem hasCompactSupport_weighted (f : Point d → ℝ) (hr : 0 ≤ R - v * s) :
    HasCompactSupport (fun x => coneWeight n R v x₀ (s, x) * f (s, x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (R - v * s))
  exact (Function.support_mul_subset_left _ _).trans
    ((support_coneWeight_slice n R v x₀ s hr).trans ball_subset_closedBall)

theorem integrable_weighted (ho : RelOpen T D) (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (ht : t₁ ≤ T) (hr : 0 < R - v * t₁) (hf : ContinuousOn f D) (hs : s ∈ Icc 0 t₁) :
    Integrable (fun x => coneWeight n R v x₀ (s, x) * f (s, x)) volume := by
  have hc : Continuous (fun x => coneWeight n R v x₀ (s, x) * f (s, x)) :=
    (continuousOn_weighted n ho hv hD ht hr hf).comp_continuous
      (f := fun x => (s, x)) (continuous_const.prodMk continuous_id) (fun _ => hs)
  exact hc.integrable_of_hasCompactSupport
    (hasCompactSupport_weighted n f (prefix_radius_nonneg hv hr hs))

theorem integrable_weightedDt (ho : RelOpen T D) (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (ht : t₁ ∈ Ioc 0 T) (hr : 0 < R - v * t₁) (hf : Regular T D f) (hs : s ∈ Icc 0 t₁) :
    Integrable (fun x => weightedDt T (coneWeight n R v x₀) f (s, x)) volume := by
  have hc : Continuous (fun x => weightedDt T (coneWeight n R v x₀) f (s, x)) :=
    (continuousOn_weightedDt n ho hv hD ht hr hf).comp_continuous
      (f := fun x => (s, x)) (continuous_const.prodMk continuous_id) (fun _ => hs)
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R) ?_)
  intro x hx
  by_contra hout
  exact hx (weightedDt_eq_zero n (p := (s, x)) (ht.1.trans_le ht.2)
    ⟨hs.1, hs.2.trans ht.2⟩ (prefix_radius_nonneg hv hr hs) (outside_ball hv hs.1 hout))

/-- Integrating one spatial derivative of a weighted field gives zero. -/
theorem integral_weightedDx (ho : RelOpen T D) (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (ht : t₁ ∈ Ioc 0 T) (hr : 0 < R - v * t₁) (hf : Regular T D f) (j : Fin d)
    (hs : s ∈ Icc 0 t₁) :
    Integrable (fun x => weightedDx (coneWeight n R v x₀) f j (s, x)) volume ∧
    (∫ x, weightedDx (coneWeight n R v x₀) f j (s, x)) = 0 := by
  have hc : Continuous (fun x => weightedDx (coneWeight n R v x₀) f j (s, x)) :=
    (continuousOn_weightedDx n ho hv hD ht hr hf j).comp_continuous
      (f := fun x => (s, x)) (continuous_const.prodMk continuous_id) (fun _ => hs)
  exact integral_compact_partial j
    (hasCompactSupport_weighted n f (prefix_radius_nonneg hv hr hs)) hc
    (fun x => hasDerivAt_weighted_space n hv hD ht hr hf j (p := (s, x)) hs)

/-- Integrate the time product rule on a fixed compact ball and then
identify both integrals with whole-space integrals on each slice. -/
theorem integral_weightedDt (ho : RelOpen T D) (hv : 0 ≤ v) (hD : closedCone T R v x₀ ⊆ D)
    (ht : t₁ ∈ Ioc 0 T) (hr : 0 < R - v * t₁) (hf : Regular T D f) :
    ContinuousOn (fun s => ∫ x, weightedDt T (coneWeight n R v x₀) f (s, x)) (Icc 0 t₁) ∧
    ∀ s ∈ Icc 0 t₁, HasDerivWithinAt (fun t => ∫ x, coneWeight n R v x₀ (t, x) * f (t, x))
      (∫ x, weightedDt T (coneWeight n R v x₀) f (s, x)) (Icc 0 t₁) s := by
  let K := closedBall x₀ R
  let F : ℝ → Eucl d → ℝ := fun s x => coneWeight n R v x₀ (s, x) * f (s, x)
  let G : ℝ → Eucl d → ℝ := fun s x => weightedDt T (coneWeight n R v x₀) f (s, x)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hF : ContinuousOn (Function.uncurry F) (Icc 0 t₁ ×ˢ K) :=
    (continuousOn_weighted n ho hv hD ht.2 hr hf.cont).mono (fun _ hp => hp.1)
  have hG : ContinuousOn (Function.uncurry G) (Icc 0 t₁ ×ˢ K) :=
    (continuousOn_weightedDt n ho hv hD ht hr hf).mono (fun _ hp => hp.1)
  have hFI (s : ℝ) (hs : s ∈ Icc 0 t₁) : (∫ x, F s x) = ∫ x in K, F s x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    exact mul_eq_zero_of_left (coneWeight_eq_zero n R v x₀ (p := (s, x))
      (prefix_radius_nonneg hv hr hs) (outside_ball hv hs.1 hx)) _
  have hGI (s : ℝ) (hs : s ∈ Icc 0 t₁) : (∫ x, G s x) = ∫ x in K, G s x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    exact weightedDt_eq_zero n (p := (s, x)) (ht.1.trans_le ht.2) ⟨hs.1, hs.2.trans ht.2⟩
      (prefix_radius_nonneg hv hr hs) (outside_ball hv hs.1 hx)
  refine ⟨(continuousOn_setIntegral_compact (μ := volume) hK hG).congr hGI, ?_⟩
  intro s hs
  have hder := hasDerivWithinAt_setIntegral_compact (μ := volume) (convex_Icc 0 t₁) hK hF hG
    (fun t ht' x _ => hasDerivWithinAt_weighted n hv hD ht hr hf (p := (t, x)) ht') hs
  rw [← hGI s hs] at hder
  exact hder.congr hFI (hFI s hs)

end Curvature.Wave
