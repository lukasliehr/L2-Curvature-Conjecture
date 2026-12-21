import Curvature.Geometry.Temporal.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Which side of a smooth level has larger clock values?

For `st:finite-P1:cauchy-restriction`, the clock has no local extremum
at an interior point because its differential is nonzero. On each
connected half of a small coordinate ball it cannot cross the central
value away from the level plane. These two observations determine the
sign, without using the clock itself as a smooth chart.
-/

open Filter Module Set Manifold IsManifold Metric
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain}
    {p : M}

theorem no_extremum {g : BilinearField I M} (h : clockSquare I g t p < 0)
    (hi : I.IsInteriorPoint p) : ¬IsLocalExtr t p := by
  intro he
  have he' : IsLocalExtr t ((extChartAt I p).symm (extChartAt I p p)) := by
    rwa [(extChartAt I p).left_inv (mem_extChartAt_source p)]
  have he'' := (he'.comp_continuous (continuousAt_extChartAt_symm (I := I) p)).fderiv_eq_zero
  have h₀ : mfderiv I 𝓘(ℝ,ℝ) t p = 0 := by
    rw [mfderiv]
    split
    · rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi)]
      exact he''
    · rfl
  have hd : mvfderiv I t p = 0 := by
    rw [mvfderiv,h₀,ContinuousLinearMap.comp_zero]
  rw [clockSquare,gradient,hd,map_zero,map_zero] at h
  exact lt_irrefl _ h

private theorem signs_opposite {x : Temporal.Model} {r a : ℝ} {f : Temporal.Model → ℝ}
    (hc : ContinuousOn f (ball x r)) (he : ∀ y ∈ ball x r, f y = a ↔ y.1 = 0)
    {u v : Temporal.Model} (hu : u ∈ ball x r) (hv : v ∈ ball x r)
    (h₁ : f u < a) (h₂ : a < f v) : u.1 * v.1 < 0 := by
  have force (S : Set Temporal.Model) (hS : Convex ℝ S) (hU : u ∈ S) (hV : v ∈ S)
      (hne : ∀ y ∈ S, y.1 ≠ 0) : False := by
    obtain ⟨y,hy,hy'⟩ := ((convex_ball x r).inter hS).isPreconnected.intermediate_value
      ⟨hu,hU⟩ ⟨hv,hV⟩ (hc.mono inter_subset_left) (show a ∈ Icc (f u) (f v) from ⟨h₁.le,h₂.le⟩)
    exact hne _ hy.2 ((he _ hy.1).mp hy')
  have hlin : IsLinearMap ℝ (Prod.fst : Temporal.Model → ℝ) :=
    (LinearMap.fst ℝ ℝ X).isLinear
  rcases lt_or_gt_of_ne (mt (he u hu).mpr h₁.ne) with hu'|hu' <;>
    rcases lt_or_gt_of_ne (mt (he v hv).mpr h₂.ne') with hv'|hv'
  · exact (force _ (convex_halfSpace_lt hlin 0) hu' hv' (fun _ h => ne_of_lt h)).elim
  · exact mul_neg_of_neg_of_pos hu' hv'
  · exact mul_neg_of_pos_of_neg hu' hv'
  · exact (force _ (convex_halfSpace_gt hlin 0) hu' hv' (fun _ h => ne_of_gt h)).elim

/-- After a possible reflection, nonnegative first coordinate is locally
equivalent to being at or after the central clock value. -/
theorem local_side (c : Temporal.FlatChart I J t p)
    (hc : Continuous t) (hn : ¬IsLocalExtr t p) (hj : t p ∉ J.ends) :
    ∃ (ε : ℝ) (V : Set Temporal.Model), ε * ε = 1 ∧ IsOpen V ∧ c.e p ∈ V ∧
      V ⊆ c.e.target ∧ ∀ y ∈ V,
        (t p ≤ t (c.e.symm y) ↔ 0 ≤ ε * y.1) ∧ (t (c.e.symm y) ≤ t p ↔ ε * y.1 ≤ 0) := by
  have ho : IsOpen c.e.target := by
    rw [c.target]
    simpa [hj] using c.isOpen
  obtain ⟨r,hr,hV⟩ := Metric.isOpen_iff.mp ho _ (c.e.map_source c.mem)
  let V := ball (c.e p) r
  let f := t ∘ c.e.symm
  have hf : ContinuousOn f V := (hc.comp_continuousOn c.continuous_inv).mono hV
  have he (y) (hy : y ∈ V) : f y = t p ↔ y.1 = 0 := by
    rw [show f y = t (c.e.symm y) from rfl,c.level _ (c.e.map_target (hV hy)),c.e.right_inv (hV hy)]
  have hq : ∀ᶠ q in 𝓝 p, q ∈ c.e.source ∧ c.e q ∈ V := by
    have H := (c.continuous.continuousAt (c.open_source.mem_nhds c.mem)).preimage_mem_nhds
      (ball_mem_nhds (c.e p) hr)
    exact (c.open_source.eventually_mem c.mem).and H
  have hl : ∃ u ∈ V, f u < t p := by
    by_contra! h
    apply hn
    left
    filter_upwards [hq] with q H
    simpa only [f,Function.comp_apply,c.e.left_inv H.1] using h (c.e q) H.2
  have hh0 : ∃ v ∈ V, t p < f v := by
    by_contra! h
    apply hn
    right
    filter_upwards [hq] with q H
    simpa only [f,Function.comp_apply,c.e.left_inv H.1] using h (c.e q) H.2
  obtain ⟨u,hu,hl⟩ := hl
  obtain ⟨v,hv,hh⟩ := hh0
  have ho' := signs_opposite hf he hu hv hl hh
  have hex : ∃ ε : ℝ, ε * ε = 1 ∧ ε * u.1 < 0 ∧ 0 < ε * v.1 := by
    rcases mul_neg_iff.mp ho' with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact ⟨-1,by norm_num,by simpa using ha,by simpa using hb⟩
    · exact ⟨1,by norm_num,by simpa using ha,by simpa using hb⟩
  obtain ⟨ε,hε,h₁,h₂⟩ := hex
  refine ⟨ε,V,hε,isOpen_ball,mem_ball_self hr,hV,fun y hy => ?_⟩
  change (t p ≤ f y ↔ _) ∧ (f y ≤ t p ↔ _)
  rcases lt_trichotomy (f y) (t p) with h|h|h
  · have h' : (ε * y.1) * (ε * v.1) < 0 := by
      rw [mul_mul_mul_comm,hε,one_mul]
      exact signs_opposite hf he hy hv h hh
    have hy' := neg_of_mul_neg_left h' h₂.le
    exact ⟨iff_of_false h.not_ge hy'.not_ge,iff_of_true h.le hy'.le⟩
  · simp [h,(he y hy).mp h]
  · have h' : (ε * u.1) * (ε * y.1) < 0 := by
      rw [mul_mul_mul_comm,hε,one_mul]
      exact signs_opposite hf he hu hy hl h
    have hy' := pos_of_mul_neg_right h' h₁.le
    exact ⟨iff_of_true h.le hy'.le,iff_of_false h.not_ge hy'.not_ge⟩

end Curvature.TimeCut
