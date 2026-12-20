import Curvature.Harmonic.Gluing.Basic

/-!
# Chart representatives of the pointed ball

The last assertion of `st:fd019-3:gluing`. Existence uses the cutoff
cover. A single tail for the finitely many pairs with the base label
then bounds all representations, including those from other labels.
-/

open Filter Metric Set Manifold Finset
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.EuclideanData

open Approximation
local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] {g : ∀ j, BilinearField I (M j)}
    {hg : ∀ j, IsRiemannian I (g j)} {p : ∀ j, M j} {ε s : ℝ} {A : Type v} [Fintype A]
    (D : EuclideanData hg p ε 1 s A)

theorem represent (n : ℕ) {q : M (D.start+n)}
    (hq : q ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8) :
    ∃ a w, w ∈ ball 0 s ∧ (D.χ a n).symm w = q := by
  have h := D.cover n q ⟨by norm_num,hq.2.trans (ENNReal.ofReal_le_ofReal (by norm_num))⟩
  by_contra hn
  have he (a : A) : extend (D.χ a n) s D.ψ q = 0 := by
    refine extend_of_notMem ?_
    rintro ⟨w,hw,hq⟩
    exact hn ⟨a,w,hw,hq⟩
  simp only [he,sum_const_zero] at h
  exact zero_lt_one.not_ge h

theorem representation_bound :
    ∀ᶠ n in atTop, ∀ q ∈ closedBall (hg (D.start+n)) (p (D.start+n)) 8,
      ∀ a w, w ∈ ball 0 s → (D.χ a n).symm w = q →
        ‖D.h a w‖ ≤ 33/4 ∧ w ∈ D.patch a := by
  have hs := D.positive
  filter_upwards [eventually_all.mpr fun a => Metric.tendstoUniformlyOn_iff.mp
    (D.distances D.base a) (1/4) (by norm_num)] with n hn q hq a w hw he
  have hw' : w ∈ ball 0 (2*s) := ball_subset_ball (by linarith) hw
  have hb := hn a (0,w) ⟨mem_ball_self (by positivity),hw'⟩
  simp only [D.center,D.origin,dist_zero_left,he,Real.dist_eq] at hb
  have hd := ENNReal.toReal_le_of_le_ofReal (by norm_num) hq.2
  have hm : ‖D.h a w‖ ≤ 33/4 := by linarith [(abs_lt.mp hb).2]
  exact ⟨hm,ball_subset_ball (by linarith) hw,mem_ball_zero_iff.mpr (by linarith)⟩

end Curvature.Harmonic.EuclideanData
