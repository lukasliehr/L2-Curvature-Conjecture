import Curvature.Optical.Initial.Paths

/-!
# Smooth parameter dependence in the path norm

A compact-parameter lemma for `st:fm043-1:parameter-ode`. The time
argument of the original equation will be a parameter on a closed strip.
All derivatives below are relative to that parameter set.
-/

open Filter Metric Set Curvature.Optical Curvature.Parabolic
open scoped ContDiff Topology

noncomputable section

namespace Curvature.ParameterODE

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {D : Set E} {f : ℝ × E → F} {x : E}

def sectionPath (a b : ℝ) (f : ℝ × E → F) (x : E) : Path a b F :=
  substitute a b f (constantPath a b x)

omit [NormedSpace ℝ F] in
theorem sectionPath_apply (hf : ContinuousOn f (Icc a b ×ˢ D)) (hx : x ∈ D)
    (t : Icc a b) : sectionPath a b f x t = f (t, x) :=
  substitute_apply hf (p := constantPath a b x) (fun u => ⟨u.property, hx⟩) t

omit [NormedSpace ℝ F] in
theorem sectionPath_continuous (hf : ContinuousOn f (Icc a b ×ˢ D)) :
    ContinuousOn (sectionPath a b f) D :=
  (continuousOn_substitute a b hf).comp (constantPath a b).continuous.continuousOn
    (fun _ hx u => ⟨u.property, hx⟩)

/-- The mean value bound holds uniformly in all path arguments.
The coefficient varies in the supremum norm by joint continuity. -/
theorem sectionPath_deriv (hD : Convex ℝ D)
    {g : ℝ × E → E →L[ℝ] F} (hf : ContinuousOn f (Icc a b ×ˢ D))
    (hg : ContinuousOn g (Icc a b ×ˢ D))
    (hd : ∀ t ∈ Icc a b, ∀ y ∈ D, HasFDerivWithinAt (fun z => f (t,z)) (g (t,y)) D y)
    (hx : x ∈ D) :
    HasFDerivWithinAt (sectionPath a b f)
      ((coefficientMap (sectionPath a b g x)).comp (constantPath a b)) D x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, ht⟩ := Metric.continuousWithinAt_iff.mp
    (sectionPath_continuous hg _ hx) ε hε
  let S := ball x δ ∩ D
  have hc : Convex ℝ S := (convex_ball x δ).inter hD
  have hs : S ∈ 𝓝[D] x := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)) self_mem_nhdsWithin
  filter_upwards [hs] with y hy
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun t => ?_
  simp only [ContinuousMap.sub_apply, ContinuousLinearMap.comp_apply, coefficientMap_apply,
    sectionPath_apply hf hy.2, sectionPath_apply hf hx, sectionPath_apply hg hx]
  refine hc.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun z => f (t,z)) (f' := fun z => g (t,z)) (φ := g (t,x))
    (fun z hz => (hd t t.property z hz.2).mono inter_subset_right) (fun z hz => ?_)
    ⟨mem_ball_self hδ, hx⟩ hy
  have hl := ht hz.2 hz.1
  rw [dist_eq_norm] at hl
  have hl' := ((sectionPath a b g z - sectionPath a b g x).norm_coe_le_norm t).trans hl.le
  simpa only [ContinuousMap.sub_apply, sectionPath_apply hg hz.2, sectionPath_apply hg hx] using hl'

/-- The derivative target for each induction step is again a space
of continuous linear maps. The parameter space is unchanged. -/
theorem sectionPath_smooth (hab : a < b) (hD : Convex ℝ D) (hu : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ D)) :
    ContDiffOn ℝ ∞ (sectionPath a b f) D := by
  have hU := (uniqueDiffOn_Icc hab).prod hu
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact sectionPath_continuous hf.continuousOn
  | succ n ih =>
    let g (q : ℝ × E) :=
      (fderivWithin ℝ f (Icc a b ×ˢ D) q).comp (ContinuousLinearMap.inr ℝ ℝ E)
    have hg : ContDiffOn ℝ ∞ g (Icc a b ×ˢ D) :=
      (hf.fderivWithin hU (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_comp contDiffOn_const
    have hd (t : ℝ) (ht : t ∈ Icc a b) (y : E) (hy : y ∈ D) :
        HasFDerivWithinAt (fun z => f (t,z)) (g (t,y)) D y := by
      have ht' : HasFDerivWithinAt (fun z => (t,z)) (ContinuousLinearMap.inr ℝ ℝ E) D y :=
        (hasFDerivAt_const t y).hasFDerivWithinAt.prodMk (hasFDerivWithinAt_id y D)
      exact ((hf.differentiableOn (by simp)) (t,y) ⟨ht,hy⟩).hasFDerivWithinAt.comp y
        ht' (fun _ hz => ⟨ht,hz⟩)
    have hd' {x : E} (hx : x ∈ D) := sectionPath_deriv hD hf.continuousOn hg.continuousOn hd hx
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hu]
    refine ⟨fun _ hx => (hd' hx).differentiableWithinAt, by simp, ?_⟩
    let L : Path a b (E →L[ℝ] F) →L[ℝ] Path a b E →L[ℝ] Path a b F := coefficientMap
    have hr : ContDiffOn ℝ n (L ∘ sectionPath a b g) D :=
      (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Path a b (E →L[ℝ] F))
        (F := Path a b E →L[ℝ] Path a b F) L).comp_contDiffOn (ih hg)
    exact (hr.clm_comp (contDiffOn_const (c := constantPath (E := E) a b))).congr
      fun _ hx => (hd' hx).fderivWithin (hu _ hx)

end Curvature.ParameterODE
