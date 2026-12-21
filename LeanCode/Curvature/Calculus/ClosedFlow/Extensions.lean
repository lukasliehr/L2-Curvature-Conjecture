import Curvature.Calculus.ClosedFlow.Charts

/-!
# Smoothness from continuous limits of interior derivatives

On a closed time interval times an open set, continuous extensions
of the joint interior derivatives give the actual within-derivatives.
Local spatial balls suffice, so no convexity of the open set is needed.

See `st:fm094-1:closed-flow`.
-/

open Filter Set Metric
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Calculus.ClosedFlow

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {O : Set E} {f : ℝ × E → F}

private theorem slab_derivative {g : ℝ × E → (ℝ × E) →L[ℝ] F} (hab : a < b)
    (hc : ContinuousOn f (Icc a b ×ˢ O)) (hg : ContinuousOn g (Icc a b ×ˢ O))
    (hd : ∀ p ∈ Ioo a b ×ˢ O, HasFDerivAt f (g p) p) (ho : IsOpen O)
    (p : ℝ × E) (hp : p ∈ Icc a b ×ˢ O) :
    HasFDerivWithinAt f (g p) (Icc a b ×ˢ O) p := by
  obtain ⟨r,hr,hB⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp.2)
  let A := Ioo a b ×ˢ ball p.2 r
  have he : closure A = Icc a b ×ˢ closedBall p.2 r := by
    unfold A
    rw [closure_prod_eq,closure_Ioo hab.ne,closure_ball p.2 hr.ne']
  have hs : closure A ⊆ Icc a b ×ˢ O := he.symm ▸ prod_mono Subset.rfl hB
  have hi : A ⊆ Icc a b ×ˢ O := subset_closure.trans hs
  have hd' (q) (hq : q ∈ A) := hd q ⟨hq.1,(hi hq).2⟩
  have ht : Tendsto (fun q => fderiv ℝ f q) (𝓝[A] p) (𝓝 (g p)) :=
    (show Tendsto g (𝓝[A] p) (𝓝 (g p)) from (hg p hp).mono hi).congr'
      (by filter_upwards [self_mem_nhdsWithin] with q hq using (hd' q hq).fderiv.symm)
  refine (hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun q hq => (hd' q hq).differentiableAt.differentiableWithinAt)
    ((convex_Ioo a b).prod (convex_ball _ _)) (isOpen_Ioo.prod isOpen_ball)
    (fun q hq => (hc q (hs hq)).mono hi) ht).mono_of_mem_nhdsWithin ?_
  rw [he]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds p.2 hr))] with q hq hq'
  exact ⟨hq.1,hq'⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 450000 in
theorem smooth_of_extensions (hab : a < b) (ho : IsOpen O)
    (hc : ContinuousOn f (Icc a b ×ˢ O)) (hf : ContDiffOn ℝ ∞ f (Ioo a b ×ˢ O))
    (he : ∀ j : ℕ, ∃ g, ContinuousOn g (Icc a b ×ˢ O) ∧
      EqOn g (iteratedFDeriv ℝ (j+1) f) (Ioo a b ×ˢ O)) :
    ContDiffOn ℝ ∞ f (Icc a b ×ˢ O) := by
  let A := Ioo a b ×ˢ O
  let D := Icc a b ×ˢ O
  have hA : IsOpen A := isOpen_Ioo.prod ho
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod ho.uniqueDiffOn
  have hG (j : ℕ) : ∃ g, ContinuousOn g D ∧ EqOn g (iteratedFDeriv ℝ j f) A ∧
      (j = 0 → EqOn g (iteratedFDeriv ℝ j f) D) := by
    cases j with
    | zero =>
      refine ⟨iteratedFDeriv ℝ 0 f,?_,fun _ _ => rfl,fun _ => fun _ _ => rfl⟩
      rw [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ (ℝ × E) F).symm.continuous.comp_continuousOn hc
    | succ j =>
      obtain ⟨g,hg,hg'⟩ := he j
      exact ⟨g,hg,hg',by simp⟩
  choose G hC hE h₀ using hG
  let L (j : ℕ) : ((ℝ × E) [×(j+1)]→L[ℝ] F) →L[ℝ] ((ℝ × E) →L[ℝ] (ℝ × E) [×j]→L[ℝ] F) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => ℝ × E)
      F).toContinuousLinearEquiv.toContinuousLinearMap
  have hd (j : ℕ) (p) (hp : p ∈ D) :
      HasFDerivWithinAt (G j) (L j (G (j+1) p)) D p := by
    refine slab_derivative hab (hC j) ((L j).continuous.comp_continuousOn (hC (j+1)))
      ?_ ho p hp
    intro q hq
    have h := (hf.contDiffAt (hA.mem_nhds hq)).differentiableAt_iteratedFDeriv
      (m := j) (by exact_mod_cast (show (j : ℕ∞) < ⊤ by simp))
    have hh := h.hasFDerivAt.congr_of_eventuallyEq
      ((hE j).eventuallyEq_of_mem (hA.mem_nhds hq))
    rw [fderiv_iteratedFDeriv,Function.comp_apply,← hE (j+1) hq] at hh
    exact hh
  have h (n j : ℕ) : ContDiffOn ℝ n (G j) D := by
    induction n generalizing j with
    | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using hC j
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hD]
      have hstep : ContDiffOn ℝ n ((L j) ∘ G (j+1)) D :=
        (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := (ℝ × E) [×(j+1)]→L[ℝ] F)
          (F := (ℝ × E) →L[ℝ] (ℝ × E) [×j]→L[ℝ] F) (L j)).comp_contDiffOn (ih (j+1))
      exact ⟨fun p hp => (hd j p hp).differentiableWithinAt,by simp,
        hstep.congr
          (fun p hp => (hd j p hp).fderivWithin (hD p hp))⟩
  have h' : ContDiffOn ℝ ∞ (G 0) D := contDiffOn_infty.mpr (fun n => h n 0)
  refine ((continuousMultilinearCurryFin0 ℝ (ℝ × E) F).contDiff.comp_contDiffOn h').congr ?_
  intro p hp
  simp [h₀ 0 rfl hp,iteratedFDeriv_zero_eq_comp]

end Curvature.Calculus.ClosedFlow
