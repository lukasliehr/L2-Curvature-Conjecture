import Curvature.Extension.Ball.Density.Transfer

/-!
# One linear extension at orders zero, one and two

Part 1, Lemma 4.31 (`st:fourier:ball-extension`). The quotient map is
given by one pointwise formula. Ordered derivative norms are the
Euclidean tuple norms, with both mixed entries included in the Hessian.
See `ordered_iff_cartesian`, `ordered_le_cartesian` and
`cartesian_le_ordered` for the comparison with the multi-index convention.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d : ℕ} [NeZero d] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : ℝ} {p : ℝ≥0∞}

/-- One operator works for every derivative order through two, with the
same cutoff and reflection maps at every exponent. The scalar field can
be either real or complex, using the underlying real Hilbert norm. -/
theorem Cutoff.ball_extension (χ : Cutoff d) (𝕜 : Type*) [NormedField 𝕜]
    [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : Domain d)
    (hR : 0 < R) (hp : 1 ≤ p) (hpt : p < ⊤) :
    letI : Fact (1 ≤ p) := ⟨hp⟩
    ∃ B : Lp E p (volume.restrict (ball c R)) →L[𝕜] Lp E p (volume : Measure (Domain d)),
      (∀ u, ⇑(B u) =ᵐ[volume] χ.extend c R u ∧
        ⇑(B u) =ᵐ[volume.restrict (ball c R)] ⇑u ∧ ‖B u‖ ≤ Cutoff.M₀ d p * ‖u‖) ∧
      (∀ k : ℕ, k ≤ 2 → ∀ (u : Lp E p (volume.restrict (ball c R))) G T, OrderedData (BallApprox.domain c R) k p (⇑u) G T →
        ∃ G' T', OrderedData ⊤ k p (⇑(B u)) G' T' ∧
          (orderedSize ⊤ k p (⇑(B u)) G' T').toReal ≤
            χ.bound k R p * (orderedSize (BallApprox.domain c R) k p (⇑u) G T).toReal) ∧
      (∀ (u : Lp E p (volume.restrict (ball c R))) f, ⇑u =ᵐ[volume.restrict (ball c R)] f → SmoothAtBall f c R →
        ∃ v, ⇑(B u) =ᵐ[volume] v ∧ HasCompactSupport v ∧ ContDiff ℝ 1 v ∧
          EqOn v f (closedBall c R)) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  let B := χ.operator (E := E) 𝕜 c hR hpt
  refine ⟨B, fun u ↦ ⟨χ.operator_ae _ _ _ _ _, χ.operator_restrict _ _ _ _ _,
    χ.operator_bound _ _ _ _ _⟩, ?_, ?_⟩
  · intro k hk u G T hu
    obtain ⟨G', T', hd, he⟩ := χ.ordered_extension hR hp hpt hk hu
    have hB : χ.extend c R u =ᵐ[volume.restrict
        ((⊤ : TopologicalSpace.Opens (Domain d)) : Set (Domain d))] ⇑(B u) := by
      simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using!
        (χ.operator_ae 𝕜 c hR hpt u).symm
    refine ⟨G', T', hd.change_value hB, ?_⟩
    rw [← orderedSize_congr hB]
    have hfin := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := χ.bound k R p)) hu.finite
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (χ.bound_pos hR k p).le] using!
      ENNReal.toReal_mono hfin.ne he
  · intro u f hu hf
    exact ⟨χ.extend c R f, (χ.operator_ae 𝕜 c hR hpt u).trans (χ.extend_congr hR hu),
      χ.extend_compact hR f c, χ.extend_C1 hR hf, χ.agrees c R f⟩

end Curvature.Extension.Ball.Density
