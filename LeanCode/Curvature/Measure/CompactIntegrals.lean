import Curvature.Analysis.CompactParameter
import Curvature.Wave.CompactPartial
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Compactly supported integrals on open domains

Part 2, Lemma 10.7 (`st:fm010-1:compact-integrals`). The hypotheses
refer only to the open domain. In the time-dependent assertion the time
set need not be connected, and the same compact spatial set works
throughout the domain.
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω K : Set E}

/-- A C¹ scalar with support in the prescribed compact subset of an open
domain has integrable partials, with zero integral. -/
theorem compact_partial_open (hΩ : IsOpen Ω) (hK : IsCompact K) (hsub : K ⊆ Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hz : ∀ x ∈ Ω \ K, f x = 0)
    {v : E} (hv : ‖v‖ = 1) :
    IntegrableOn (fun x ↦ fderiv ℝ f x v) Ω ∧ (∫ x in Ω, fderiv ℝ f x v) = 0 := by
  let g := Ω.indicator f
  have he (x) (hx : x ∈ Ω) : g =ᶠ[𝓝 x] f :=
    (hΩ.eventually_mem hx).mono fun _ hy ↦ indicator_of_mem hy f
  have ho (x) (hx : x ∉ K) : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.eventually_mem hx] with y hy
    by_cases h : y ∈ Ω
    · exact (indicator_of_mem h f).trans (hz y ⟨h, hy⟩)
    · exact indicator_of_notMem h f
  have hg : ContDiff ℝ 1 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Ω
    · exact (hf.contDiffAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq (he x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (ho x (mt (@hsub x) hx))
  have hs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦
      by_contra fun h ↦ hx (ho x h).eq_of_nhds
  have hc : Continuous (fun x ↦ fderiv ℝ g x v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨hi, hzero⟩ := Wave.integral_compact_directional hv hs hc
    (fun x ↦ (hg.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v)
  have heq : EqOn (fun x ↦ fderiv ℝ f x v) (fun x ↦ fderiv ℝ g x v) Ω :=
    fun x hx ↦ congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (he x hx).fderiv_eq.symm
  refine ⟨hi.integrableOn.congr_fun heq.symm hΩ.measurableSet, ?_⟩
  rw [setIntegral_congr_fun hΩ.measurableSet heq,
    setIntegral_eq_integral_of_forall_compl_eq_zero, hzero]
  intro x hx
  rw [(ho x (mt (@hsub x) hx)).fderiv_eq]
  simp

/-- Coordinate case. In dimension zero there is no index `i`. -/
theorem compact_coordinate_integral {d : ℕ} {U L : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hL : IsCompact L) (hs : L ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hz : ∀ x ∈ U \ L, f x = 0) (i : Fin d) :
    (∫ x in U, fderiv ℝ f x (EuclideanSpace.single i 1)) = 0 :=
  (compact_partial_open hU hL hs hf hz (by simp)).2

private theorem localize_compact_integral (hΩ : IsOpen Ω) (hK : IsCompact K) (hs : K ⊆ Ω)
    {f : E → ℝ} (hf : ContinuousOn f Ω) (hz : ∀ x ∈ Ω \ K, f x = 0) :
    IntegrableOn f Ω ∧ (∫ x in Ω, f x) = ∫ x in K, f x := by
  have hi : IntegrableOn f K := (hf.mono hs).integrableOn_compact hK
  have he : EqOn (K.indicator f) f Ω := by
    intro x hx
    by_cases h : x ∈ K
    · exact indicator_of_mem h f
    · exact (indicator_of_notMem h f).trans (hz x ⟨hx, h⟩).symm
  refine ⟨(hi.integrable_indicator hK.measurableSet).integrableOn.congr_fun he
    hΩ.measurableSet, ?_⟩
  rw [← setIntegral_congr_fun hΩ.measurableSet he, integral_indicator hK.measurableSet,
    Measure.restrict_restrict_of_subset hs]

/-- Integrability of both sections and differentiation under the integral.
The time derivative is the evaluation of the ambient derivative on `(1,0)`. -/
theorem compact_time_integral {I : Set ℝ} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hs : K ⊆ Ω) {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ 1 f (I ×ˢ Ω)) (hz : ∀ t ∈ I, ∀ x ∈ Ω \ K, f (t,x) = 0)
    {t : ℝ} (ht : t ∈ I) :
    IntegrableOn (fun x ↦ f (t,x)) Ω ∧
    IntegrableOn (fun x ↦ fderiv ℝ f (t,x) (1,0)) Ω ∧
    HasDerivAt (fun s ↦ ∫ x in Ω, f (s,x)) (∫ x in Ω, fderiv ℝ f (t,x) (1,0)) t := by
  let D := fun p ↦ fderiv ℝ f p (1,0)
  have hD : ContinuousOn D (I ×ˢ Ω) :=
    (hf.continuousOn_fderiv_of_isOpen (hI.prod hΩ) le_rfl).clm_apply continuousOn_const
  have hd (u) (hu : u ∈ I) (x) (hx : x ∈ Ω) :
      HasDerivAt (fun s ↦ f (s,x)) (D (u,x)) u :=
    ((hf.contDiffAt ((hI.prod hΩ).mem_nhds ⟨hu, hx⟩)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id' u).prodMk (hasDerivAt_const _ _))
  have hloc (u) (hu : u ∈ I) := localize_compact_integral hΩ hK hs
    (hf.continuousOn.comp (f := fun x ↦ (u,x)) (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ ⟨hu, hx⟩) (hz u hu)
  have hDz (x) (hx : x ∈ Ω \ K) : D (t,x) = 0 := by
    have h := hd t ht x hx.1
    exact (h.congr_of_eventuallyEq ((hI.eventually_mem ht).mono
      (fun s hsi ↦ (hz s hsi x hx).symm))).unique (hasDerivAt_const _ _)
  have hlocD := localize_compact_integral hΩ hK hs
    (hD.comp (f := fun x ↦ (t,x)) (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ ⟨ht, hx⟩) hDz
  refine ⟨(hloc t ht).1, hlocD.1, ?_⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  have h := hasDerivWithinAt_setIntegral_compact (μ := volume)
    (f := fun s x ↦ f (s,x)) (g := fun s x ↦ D (s,x)) (convex_ball t ε) hK
    (hf.continuousOn.mono (prod_mono hsub hs)) (hD.mono (prod_mono hsub hs))
    (fun s hu x hx ↦ (hd s (hsub hu) x (hs hx)).hasDerivWithinAt) (mem_ball_self hε)
  have he : (∫ x in Ω, D (t,x)) = ∫ x in K, D (t,x) := hlocD.2
  rw [← he] at h
  exact (h.hasDerivAt (ball_mem_nhds _ hε)).congr_of_eventuallyEq
    ((hI.eventually_mem ht).mono fun s hu ↦ (hloc s hu).2)

end Curvature
