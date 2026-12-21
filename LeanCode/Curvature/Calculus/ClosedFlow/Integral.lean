import Curvature.Calculus.ClosedFlow.Continuation

/-!
# Differentiating the closed flow's integral equation

For `st:fm094-1:closed-flow`, a single neighbourhood of the initial
position works along the whole time segment. Differentiate the
oriented integral on this neighbourhood, in either time direction.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Calculus.ClosedFlow
open Parabolic Optical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b s r : ℝ} {D : Set E} {W : ℝ × E → F} {Z : ℝ × E → F} {u : E → F}

/-- The initial-data derivatives of the integrated equation on a box. -/
theorem integral_on_box (ho : IsOpen D) (hw : ContDiffOn ℝ ∞ W (uIcc s r ×ˢ D))
    (hi : ∀ x ∈ D, Z (s,x) = u x)
    (hd : ∀ x ∈ D, ∀ t ∈ uIcc s r,
      HasDerivWithinAt (fun v => Z (v,x)) (W (t,x)) (uIcc s r) t) :
    (∀ x ∈ D, Z (r,x) - u x = ∫ t in s..r, W (t,x)) ∧
    ∀ j : ℕ, ∀ x ∈ D, iteratedFDeriv ℝ j (fun y => Z (r,y) - u y) x =
      ∫ t in s..r, spatialJet j W (t,x) := by
  have he : EqOn (fun y => Z (r,y) - u y) (fun y => ∫ t in s..r, W (t,y)) D := by
    intro x hx
    dsimp only
    rw [← hi x hx]
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun t => Z (t,x))
      (fun t ht => (hd x hx t ht).continuousWithinAt) ?_ ?_
    · intro t ht
      exact ((hd x hx t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
    · exact (hw.continuousOn.comp (continuous_id.continuousOn.prodMk continuousOn_const)
        (fun _ ht => ⟨ht,hx⟩)).intervalIntegrable
  refine ⟨fun _ hx => he hx,fun j x hx => ?_⟩
  rw [((he.eventuallyEq_of_mem (ho.mem_nhds hx)).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  rcases lt_trichotomy s r with h|rfl|h
  · rw [uIcc_of_lt h] at hw
    exact (spatial_parameter_integral ho h.le (slab_spatial h ho hw)).2 j x hx
  · simp
  rw [uIcc_of_gt h] at hw
  have he' : (fun y => ∫ t in s..r, W (t,y)) = -(fun y => ∫ t in r..s, W (t,y)) :=
    funext fun _ => intervalIntegral.integral_symm _ _
  rw [he',iteratedFDeriv_neg_apply,
    (spatial_parameter_integral ho h.le (slab_spatial h ho hw)).2 j x hx,
    intervalIntegral.integral_symm s r,neg_neg]

variable [FiniteDimensional ℝ E] {O : Set E} {V : ℝ × E → E} {x : E}
    (hab : a < b) (ho : IsOpen O) (hv : ContDiffOn ℝ ∞ V (Icc a b ×ˢ O))
include hab ho hv

theorem flow_box (hs : s ∈ Icc a b) (hr : r ∈ times a b O V s x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ uIcc s r ×ˢ U ⊆ domain a b O V s := by
  obtain ⟨A,hA,hD⟩ := domain_open hab ho hv s
  have hx : x ∈ O := (initial_mem hr.2).2
  have h := maximal hab ho hv hs hx
  have hi := h.solution.interval.uIcc_subset h.initial.1 hr
  have hm : uIcc s r ×ˢ {x} ⊆ A := by
    rintro ⟨t,y⟩ ⟨ht,(rfl : y = x)⟩
    exact (hD.subset (mem_domain.mpr (hi ht))).2
  obtain ⟨B,U,_,hu,hB,hU,hsu⟩ :=
    generalized_tube_lemma isCompact_uIcc isCompact_singleton hA hm
  refine ⟨U ∩ O,hu.inter ho,⟨hU (mem_singleton x),hx⟩,inter_subset_right,?_⟩
  rintro ⟨t,y⟩ ⟨ht,hy⟩
  exact hD.symm.subset ⟨⟨(hi ht).1,trivial⟩,hsu ⟨hB ht,hy.1⟩⟩

theorem integral_jets (hs : s ∈ Icc a b) (hr : r ∈ times a b O V s x) :
    let Z := eval a b O V s
    let W := fun p : ℝ × E => V (p.1,Z p)
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ uIcc s r ×ˢ U ⊆ domain a b O V s ∧
      (∀ y ∈ U, Z (r,y) - y = ∫ t in s..r, W (t,y)) ∧
      ∀ j : ℕ, ∀ y ∈ U, iteratedFDeriv ℝ j (fun z => Z (r,z) - z) y =
        ∫ t in s..r, spatialJet j W (t,y) := by
  obtain ⟨U,hU,hx,hsub,hD⟩ := flow_box hab ho hv hs hr
  have hm (y) (hy : y ∈ U) := maximal hab ho hv hs (hsub hy)
  refine ⟨U,hU,hx,hsub,hD,integral_on_box (u := id) (s := s) (r := r)
    (Z := eval a b O V s) (W := fun p => V (p.1,eval a b O V s p)) hU ?_
    (fun y hy => (hm y hy).initial.2) ?_⟩
  · exact hv.comp (contDiffOn_fst.prodMk ((smooth_eval hab ho hv s).mono hD))
      (fun p hp => (hm p.2 hp.2).solution.graph p.1 (mem_domain.mp (hD hp)))
  · intro y hy t ht
    exact ((hm y hy).solution.hasDerivWithinAt t (mem_domain.mp (hD ⟨ht,hy⟩))).mono
      (fun _ hv => mem_domain.mp (hD ⟨hv,hy⟩))

end Curvature.Calculus.ClosedFlow
