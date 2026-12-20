import Curvature.Harmonic.PointedImage
import Curvature.Harmonic.LocalGluing

/-!
# Pointed charts along the approximating sequence

Use `st:fd019-3:image` in `sc:harmonic:flat-improvement` on the same
tail as the local injectivity and distance estimates. The selected
charts retain the original index of the manifold and the glued map
on their full sources, as needed by `st:fd019-3:glued-metric`.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.EuclideanData

local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, T2Space (M j)]
    [∀ j, ChartedSpace X (M j)] [∀ j, IsManifold I ∞ (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {ε s : ℝ} {A : Type v} [Fintype A]
    (D : EuclideanData hg p ε 1 s A)

theorem eventually_pointed_image :
    ∀ᶠ n in atTop, ∃ χ : OpenPartialHomeomorph (M (D.start+n)) X,
      χ ∈ maximalAtlas I ∞ (M (D.start+n)) ∧
      χ.source = (hg (D.start+n)).spatialBall (p (D.start+n)) 8 ∩ D.glued n ⁻¹' ball 0 7 ∧
      χ.target = ball 0 7 ∧ EqOn χ (D.glued n) χ.source := by
  obtain ⟨ι,hι,ht,h⟩ := D.local_gluing
  filter_upwards [h, ht.eventually (gt_mem_nhds (lt_min hι (by norm_num : (0:ℝ) < 1/4)))]
    with n hn he
  have hk : IsCompact (closedBall (hg (D.start+n)) (p (D.start+n)) 8) := by
    simpa only [mul_one] using D.compact_ball n
  exact pointed_image (hg (D.start+n)) hk isOpen_univ (subset_univ _)
    (D.glued_smooth n).contMDiffOn (D.glued_center n)
    (fun q hq => (hn.2.1 q ⟨by norm_num,le_of_lt hq⟩).1) hι
    (fun q hq => ⟨subset_univ _,(hn.2.1 q hq).2⟩) hn.1 he
    (fun q hq q' hq' => (hn.2.2 q hq q' hq').2)

/-- A single dependent family of maximal-atlas charts. On early indices
one may take the given base chart, requiring the pointed image identities
only on the common tail. -/
theorem pointed_charts :
    ∃ χ : ∀ n : ℕ, OpenPartialHomeomorph (M (D.start+n)) X,
      (∀ n, χ n ∈ maximalAtlas I ∞ (M (D.start+n))) ∧
      ∀ᶠ n in atTop,
        (χ n).source = (hg (D.start+n)).spatialBall (p (D.start+n)) 8 ∩
          D.glued n ⁻¹' ball 0 7 ∧
        (χ n).target = ball 0 7 ∧ EqOn (χ n) (D.glued n) (χ n).source := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 D.eventually_pointed_image
  have hex (n : ℕ) : ∃ χ : OpenPartialHomeomorph (M (D.start+n)) X,
      χ ∈ maximalAtlas I ∞ (M (D.start+n)) ∧ (N ≤ n →
        χ.source = (hg (D.start+n)).spatialBall (p (D.start+n)) 8 ∩ D.glued n ⁻¹' ball 0 7 ∧
        χ.target = ball 0 7 ∧ EqOn χ (D.glued n) χ.source) := by
    by_cases hn : N ≤ n
    · obtain ⟨χ,hχ,hχ'⟩ := hN n hn
      exact ⟨χ,hχ,fun _ => hχ'⟩
    · exact ⟨D.χ D.base n,D.atlas D.base n,fun h => (hn h).elim⟩
  choose χ hχ hχ' using hex
  exact ⟨χ,hχ,eventually_atTop.2 ⟨N,hχ'⟩⟩

end Curvature.Harmonic.EuclideanData
