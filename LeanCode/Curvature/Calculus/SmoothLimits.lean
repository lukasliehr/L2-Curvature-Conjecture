import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth limits on open subsets of real normed spaces

Part 2, Lemma 7.6 (`st:fm007-1:smooth-limits`). The open neighbourhood
may depend on both the point and the derivative order. Local limits
are glued by pointwise uniqueness. The derivative spaces are equipped
with their operator norms, and currying is an isometry.
-/

open Filter Set
open scoped ContDiff Topology

namespace Curvature

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set Y} {F : ℕ → Y → Z} {f : Y → Z} {g : ∀ j : ℕ, Y → Y [×j]→L[ℝ] Z}

/-- A known pointwise limit and candidates for its multilinear derivatives.
This form accepts local uniform convergence in the filter sense. -/
theorem smooth_limits_of_derivatives (hU : IsOpen U) (hF : ∀ n, ContDiffOn ℝ ∞ (F n) U)
    (hf : ∀ x ∈ U, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hg : ∀ j, TendstoLocallyUniformlyOn (fun n ↦ iteratedFDeriv ℝ j (F n)) (g j) atTop U) :
    ContDiffOn ℝ ∞ f U ∧ ∀ j, EqOn (iteratedFDeriv ℝ j f) (g j) U := by
  let C (j) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) ↦ Y) Z
  have hd (j : ℕ) (x : Y) (hx : x ∈ U) :
      HasFDerivAt (g j) (C j (g (j+1) x)) x := by
    have hu := (C j).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hg (j+1))
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn hU hu
      (f := fun n ↦ iteratedFDeriv ℝ j (F n)) ?_ (fun _ hy ↦ (hg j).tendsto_at hy) hx
    intro n y hy
    have h := (hF n).contDiffAt (hU.mem_nhds hy)
    have h' := (h.differentiableAt_iteratedFDeriv (m := j) (by
      exact_mod_cast (show (j : ℕ∞) < ⊤ by simp))).hasFDerivAt
    simpa only [C, Function.comp_apply, iteratedFDeriv_succ_eq_comp_left,
      LinearIsometryEquiv.apply_symm_apply] using! h'
  have he (j : ℕ) : EqOn (iteratedFDeriv ℝ j f) (g j) U := by
    induction j with
    | zero =>
      intro x hx
      have hh := ((continuousMultilinearCurryFin0 ℝ Y Z).symm.continuous.tendsto (f x)).comp
        (hf x hx)
      have hi := (hg 0).tendsto_at hx
      simp only [iteratedFDeriv_zero_eq_comp] at hi ⊢
      exact tendsto_nhds_unique hh hi
    | succ j ih =>
      intro x hx
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        (ih.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq, (hd j x hx).fderiv]
      exact (C j).symm_apply_apply _
  have hdiff (j : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ j f U) U :=
    (show DifferentiableOn ℝ (g j) U from
      fun x hx ↦ (hd _ _ hx).differentiableAt.differentiableWithinAt).congr
        ((iteratedFDerivWithin_of_isOpen j hU).trans (he j))
  exact ⟨(contDiffOn_iff_continuousOn_differentiableOn hU.uniqueDiffOn).mpr
    ⟨fun j _ ↦ (hdiff j).continuousOn, fun j _ ↦ hdiff j⟩, he⟩

/-- Only existence of each neighbourhood limit is assumed. The pointwise
limit and all derivatives are constructed together. -/
theorem smooth_limits (hU : IsOpen U) (hF : ∀ n, ContDiffOn ℝ ∞ (F n) U)
    (h : ∀ j : ℕ, ∀ x ∈ U, ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ G, TendstoUniformlyOn (fun n ↦ iteratedFDeriv ℝ j (F n)) G atTop W) :
    ∃ f : Y → Z, (∀ x ∈ U, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) ∧
      ContDiffOn ℝ ∞ f U ∧
      ∀ j : ℕ, ∀ x ∈ U, ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
        TendstoUniformlyOn (fun n ↦ iteratedFDeriv ℝ j (F n)) (iteratedFDeriv ℝ j f) atTop W := by
  have h₀ (j : ℕ) (x : Y) : ∃ v, x ∈ U →
      Tendsto (fun n ↦ iteratedFDeriv ℝ j (F n) x) atTop (𝓝 v) := by
    by_cases hx : x ∈ U
    · obtain ⟨_, -, hw, -, G, hG⟩ := h j x hx
      exact ⟨G x, fun _ ↦ hG.tendsto_at hw⟩
    · exact ⟨0, fun h' ↦ (hx h').elim⟩
  choose g hg using h₀
  have hu (j : ℕ) :
      TendstoLocallyUniformlyOn (fun n ↦ iteratedFDeriv ℝ j (F n)) (g j) atTop U := by
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro x hx
    obtain ⟨W, ho, hw, hs, G, hG⟩ := h j x hx
    refine ⟨W, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hw), hG.congr_right (fun y hy ↦ ?_)⟩
    exact tendsto_nhds_unique (hG.tendsto_at hy) (hg _ y (hs hy))
  let f := (continuousMultilinearCurryFin0 ℝ Y Z) ∘ g 0
  have hf (x) (hx : x ∈ U) : Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)) := by
    have he := ((continuousMultilinearCurryFin0 ℝ Y Z).continuous.tendsto _).comp (hg 0 x hx)
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply, f] using he
  obtain ⟨hc, hd⟩ := smooth_limits_of_derivatives hU hF hf hu
  refine ⟨f, hf, hc, fun j x hx ↦ ?_⟩
  obtain ⟨W, ho, hw, hs, G, hG⟩ := h j x hx
  refine ⟨W, ho, hw, hs, hG.congr_right (fun y hy ↦ ?_)⟩
  exact (tendsto_nhds_unique (hG.tendsto_at hy) (hg _ y (hs hy))).trans (hd j (hs hy)).symm

end Curvature
