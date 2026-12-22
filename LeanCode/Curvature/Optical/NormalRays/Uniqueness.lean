import Curvature.Optical.NormalData.Basic
import Curvature.Optical.Flow.Local
import Curvature.Optical.Flow.Smooth

/-!
# Comparing momenta on the interval of a phase

For `st:fd031-1:phase-momentum` only the reference momentum is
known to be nonzero everywhere. Near a coincidence both curves are
in the same open extension of the momentum equation. Work on a
relative interval there, including its initial or final time.
-/

open Filter Metric Set
open scoped ContDiff Topology

namespace Curvature.Optical.NormalData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem eq_of_germ {I : Set ℝ} {L : ℝ} (hI : Window L I)
    {Z P : ℝ → E} (hZ : ContinuousOn Z I) (hP : ContinuousOn P I) (h0 : Z 0 = P 0)
    (V : ℝ × E → E) (hg : ∀ t ∈ I, Slab.Germ I V (t,P t))
    (hdZ : ∀ t ∈ I, Z t ≠ 0 → HasDerivWithinAt Z (V (t,Z t)) I t)
    (hdP : ∀ t ∈ I, HasDerivWithinAt P (V (t,P t)) I t)
    (hne : ∀ t ∈ I, P t ≠ 0) : EqOn Z P I := by
  let S := {t : I | Z t = P t}
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI.interval.isPreconnected
  have hc : IsClosed S := isClosed_eq hZ.restrict hP.restrict
  have ho : IsOpen S := by
    refine Metric.isOpen_iff.mpr fun t ht => ?_
    have he : Z t = P t := ht
    obtain ⟨O,F,hO,hm,hF,ha⟩ := (hg t t.property).open_extension
    have hz : (t.val,Z t) ∈ O := by rw [he]; exact hm
    have hn : Z t ≠ 0 := he ▸ hne t t.property
    have near : ∀ᶠ u in 𝓝[I] t.val, (u,Z u) ∈ O ∧ (u,P u) ∈ O ∧ Z u ≠ 0 := by
      have h₁ := continuousWithinAt_id.prodMk_nhds (hZ t t.property)
      have h₂ := continuousWithinAt_id.prodMk_nhds (hP t t.property)
      have g₁ : ∀ᶠ u in 𝓝[I] t.val, (u,Z u) ∈ O := h₁ (hO.mem_nhds hz)
      have g₂ : ∀ᶠ u in 𝓝[I] t.val, (u,P u) ∈ O := h₂ (hO.mem_nhds hm)
      have g₃ : ∀ᶠ u in 𝓝[I] t.val, Z u ≠ 0 :=
        (hZ t t.property).eventually (isOpen_ne.mem_nhds hn)
      exact g₁.and (g₂.and g₃)
    obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhdsWithin_iff.mp near
    let J := ball t.val δ ∩ I
    have hj : J.OrdConnected := (convex_ball _ _).ordConnected.inter hI.interval
    have htJ : t.val ∈ J := ⟨mem_ball_self hδ,t.property⟩
    have h₁ : Solution O F J Z := by
      refine ⟨⟨_,htJ⟩,hj,hZ.mono inter_subset_right,fun _ hu => (hh hu).1,fun _ u hu => ?_⟩
      rw [ha (show (u,Z u) ∈ Slab.side I E ∩ O from ⟨⟨hu.2,trivial⟩,(hh hu).1⟩)]
      exact (hdZ u hu.2 (hh hu).2.2).mono inter_subset_right
    have h₂ : Solution O F J P := by
      refine ⟨⟨_,htJ⟩,hj,hP.mono inter_subset_right,fun _ hu => (hh hu).2.1,fun _ u hu => ?_⟩
      rw [ha (show (u,P u) ∈ Slab.side I E ∩ O from ⟨⟨hu.2,trivial⟩,(hh hu).2.1⟩)]
      exact (hdP u hu.2).mono inter_subset_right
    exact ⟨δ,hδ,fun u hu => h₁.unique h₂ hO (spatialRegular_of_smooth hO hF)
      le_top htJ he ⟨hu,u.property⟩⟩
  have hall := (show IsClopen S from ⟨hc,ho⟩).eq_univ ⟨⟨0,hI.start⟩,h0⟩
  intro t ht
  exact show (⟨t,ht⟩ : I) ∈ S from hall.symm ▸ mem_univ _

end Curvature.Optical.NormalData
