import Curvature.Einstein.State.Slab.Joint

/-!
# Bounded mixed derivatives from smooth bounded spatial jets

For `st:fd029-3:linear-step` the zeroth time partial is the given
spatial jet. Successive time derivatives in the supremum norm represent
the actual derivatives within the slab, so compactness of the time
interval gives a uniform bound without spatial compactness.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex)
open Wave (Point mixedPartial mixedIndex BoundedMixed)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} {I K : Set ℝ} {f : Field V}

theorem BCPath.spatial_bound {k : ℕ∞} (h : BCPath I k f) (hi : IsCompact I) :
    ∃ C : ℝ, ∀ t ∈ I, ∀ x : Domain, ‖f t x‖ ≤ C := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨C,hC⟩ := hi.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨C,fun t ht x => ?_⟩
  rw [← he t ht]
  exact ((w t).norm_coe_le_norm x).trans (hC t ht)

namespace BoundedJets

theorem reparam (h : BoundedJets I ⊤ f) {φ : ℝ → ℝ} (hc : ContDiffOn ℝ ∞ φ K)
    (hm : MapsTo φ K I) : BoundedJets K ⊤ (fun t => f (φ t)) := by
  refine ⟨fun _ ht => h.smooth _ (hm ht),fun α => ?_⟩
  obtain ⟨w,hw,he⟩ := h.bounded α
  exact ⟨w ∘ φ,hw.comp hc hm,fun _ ht => he _ (hm ht)⟩

private theorem directional_neg (v : Domain → V) (l : List Domain) :
    Sobolev.directional l (-v) = -Sobolev.directional l v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [Sobolev.directional,ih,fderiv_neg]
    rfl

theorem neg (h : BoundedJets I ⊤ f) : BoundedJets I ⊤ (fun t => -(f t)) := by
  refine ⟨fun _ ht => (h.smooth _ ht).neg,fun α => ?_⟩
  obtain ⟨w,hw,he⟩ := h.bounded α
  refine ⟨-w,hw.neg,fun t ht => ?_⟩
  change -⇑(w t) = Sobolev.directional _ (-(f t))
  rw [he t ht,directional_neg]
  rfl

variable (h : BoundedJets (Icc 0 T) ⊤ f) (hT : 0 < T)

include h hT

theorem mixed_path (k : ℕ) (α : MultiIndex 3) :
    BCPath (Icc 0 T) ⊤ (fun t x => mixedPartial T (mixedIndex k α)
      (fun z : Point 3 => f z.1 z.2) (t,x)) := by
  let F : Point 3 → V := fun z => f z.1 z.2
  have hc : ContDiffOn ℝ ∞ F (Wave.slab T) := h.joint_positive hT
  induction k with
  | zero =>
    obtain ⟨w,hw,he⟩ := h.bounded α
    refine ⟨w,hw,fun t ht => ?_⟩
    rw [he t ht]
    funext x
    simpa only [Wave.timePartial,iteratedDerivWithin_zero] using!
      Wave.mixedPartial_slice hT hc 0 α ht x
  | succ k ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨derivWithin w (Icc 0 T),hw.derivWithin (uniqueDiffOn_Icc hT) (by simp),fun t ht => ?_⟩
    funext x
    have hd := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt t
      ((hw.differentiableOn (by simp) _ ht).hasDerivWithinAt)
    have h₁ := (Wave.mixedPartial_time hT hc k α ht x).congr_of_mem
      (f₁ := fun s => w s x) (fun s hs => congrFun (he s hs) x) ht
    exact (hd.derivWithin (uniqueDiffOn_Icc hT _ ht)).symm.trans
      (h₁.derivWithin (uniqueDiffOn_Icc hT _ ht))

theorem bounded_mixed : BoundedMixed T (fun z : Point 3 => f z.1 z.2) := by
  intro γ
  have he : mixedIndex (γ 0) (Fin.tail γ) = γ := Fin.cons_self_tail _
  obtain ⟨C,hC⟩ := (h.mixed_path hT (γ 0) (Fin.tail γ)).spatial_bound isCompact_Icc
  rw [he] at hC
  exact ⟨C,fun p hp => hC p.1 hp p.2⟩

end BoundedJets
end Curvature.Einstein.Iteration
