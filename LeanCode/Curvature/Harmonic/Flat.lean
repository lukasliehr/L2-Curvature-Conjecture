import Curvature.Harmonic.Flat.Chain
import Curvature.Harmonic.Flat.Counting
import Curvature.Harmonic.Flat.Deck
import Curvature.Harmonic.Flat.Extension

/-!
# A metric criterion for Euclidean space

Proposition 17.30 (`sc:harmonic:flat-development`). Compactness of the
pointed balls suffices for uniform local lifting. Growth excludes a
nontrivial deck transformation of the resulting development.
-/

open Metric Set
noncomputable section

namespace Curvature.Harmonic.Flat

theorem flat_development {Y : Type*} [MetricSpace Y] (p : Y)
    (hk : ∀ R : ℝ, 0 < R → IsCompact (Metric.closedBall p R))
    (hc : Charts Y) (ht : Chains Y) (hg : Growth p) :
    ∃ H : Y ≃ᵢ X, H p = 0 := by
  obtain ⟨Φ,hp,hΦ⟩ := development hc p hk
  have hon (R : ℝ) (hR : 0 < R) : SurjOn Φ (ball 0 R) (ball p R) := by
    rw [← hp]
    exact hΦ.ball_surj hc hk ht 0 hR
  have hi : Function.Injective Φ := by
    by_contra h
    obtain ⟨A,hA,hn⟩ := hΦ.deck hc h
    exact counting_translates hg
      (fun u v => hΦ.dist_le convex_univ (mem_univ u) (mem_univ v)) hon hA hn
  have hs : Function.Surjective Φ := by
    intro y
    obtain ⟨v,_,hv⟩ := hon (dist y p + 1) (by positivity)
      (show y ∈ ball p (dist y p + 1) from mem_ball.mpr (lt_add_one _))
    exact ⟨v,hv⟩
  let e : X ≃ᵢ Y := ⟨Equiv.ofBijective Φ ⟨hi,hs⟩, hΦ.isometry_of_injective hc hk ht hi⟩
  exact ⟨e.symm,e.symm_apply_eq.mpr hp.symm⟩

end Curvature.Harmonic.Flat
