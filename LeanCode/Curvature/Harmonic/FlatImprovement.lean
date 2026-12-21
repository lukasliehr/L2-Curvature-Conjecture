import Curvature.Harmonic.Finish
import Curvature.Harmonic.GluedMetric
import Curvature.Harmonic.PointedImage.Eventual

/-!
# Improvement at a finite Euclidean approximation

Proposition 17.62 (`sc:harmonic:flat-improvement`). The index shift
is the threshold of the given approximation. On the common tail the
radius-seven charts can be restricted to radius four without changing
their ambient coordinate functions. The metric error and all its
derivatives on that ball are thus unchanged.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.EuclideanData

local notation "I" => 𝓘(ℝ, X)
universe u v
variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, T2Space (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {ε s : ℝ} {A : Type v} [Fintype A]
    (D : EuclideanData hg p ε 1 s A)

theorem shifted_charts :
    ∀ᶠ n in atTop, ∃ z, IsHarmonicChart (hg (D.start+n)) (p (D.start+n)) (5/2) ε z := by
  obtain ⟨z,hz,h⟩ := D.pointed_charts
  have ht := (D.glued_metric z (h.mono fun n hn => ⟨hz n,hn⟩)).2
  let x (n : ℕ) := ((z n).symm.restrOpen (ball 0 4) isOpen_ball).symm
  refine finish_chart (M := fun n => M (D.start+n)) (g := fun n => g (D.start+n))
    (fun n => hg (D.start+n)) (fun n => p (D.start+n)) D.tolerance x ?_ ht
  filter_upwards [h] with n hn
  obtain ⟨hs,himg,he⟩ := hn
  have hp : p (D.start+n) ∈ (z n).source := by
    rw [hs]
    refine ⟨?_,show D.glued n (p _) ∈ ball (0:X) 7 by
      rw [D.glued_center]
      exact mem_ball_self (by norm_num)⟩
    letI := (hg (D.start+n)).emetric
    change edist (p (D.start+n)) (p (D.start+n)) < ENNReal.ofReal 8
    rw [edist_self]
    positivity
  have he₀ := (he hp).trans (D.glued_center n)
  have ha : x n ∈ maximalAtlas I ∞ (M (D.start+n)) :=
    (mem_maximalAtlas_iff_contMDiffOn _).mpr
      ⟨(contMDiffOn_of_mem_maximalAtlas (hz n)).mono (fun _ hx => hx.1),
        (contMDiffOn_symm_of_mem_maximalAtlas (hz n)).mono (fun _ hx => hx.1)⟩
  exact ⟨ha,⟨hp,show z n (p _) ∈ ball (0:X) 4 by rw [he₀]; exact mem_ball_self (by norm_num)⟩,
    he₀,inter_eq_right.mpr ((ball_subset_ball (by norm_num : (4:ℝ) ≤ 7)).trans himg.symm.subset)⟩

include D in
theorem flat_improvement :
    ∀ᶠ j in atTop, (∃ z, IsHarmonicChart (hg j) (p j) (5/2) ε z) ∧
      2 < radius (hg j) ε (p j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp D.shifted_charts
  refine eventually_atTop.mpr ⟨D.start+N,fun j hj => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show D.start ≤ j by omega)
  obtain ⟨z,hz⟩ := hN n (by omega)
  exact ⟨⟨z,hz⟩,lt_of_lt_of_le (by norm_num : (2:ℝ≥0∞) < ENNReal.ofReal (5/2))
    (radius_ge _ hz)⟩

end Curvature.Harmonic.EuclideanData
