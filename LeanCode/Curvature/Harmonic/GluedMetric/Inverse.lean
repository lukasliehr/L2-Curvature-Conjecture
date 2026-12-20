import Curvature.Harmonic.LocalGluing

/-!
# Uniform inverse bounds on the comparison patches

For `st:fd019-3:glued-metric`, the centre can be any point of the
patch. The ball used to differentiate the lower bound may shrink
towards its boundary. The bound is the same at every centre.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.EuclideanData

local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, T2Space (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {ε s : ℝ} {A : Type v} [Fintype A]
    (D : EuclideanData hg p ε 1 s A)

theorem patch_inverse (a : A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, ∀ x ∈ D.patch a,
      (fderiv ℝ (D.localMap a n) x).IsInvertible ∧
        ‖(fderiv ℝ (D.localMap a n) x).inverse‖ ≤ K := by
  have hq := Real.one_le_sqrt.mpr (Real.one_le_exp D.tolerance.1.le)
  refine ⟨2 * Real.sqrt (Real.exp ε),by linarith,?_⟩
  filter_upwards [(D.localMap_mixed a).derivative_bound
    (by positivity : 0 < 1 / (2 * Real.sqrt (Real.exp ε)))] with n hn x hx
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (D.patch_open a) x hx
  have hs := D.positive
  obtain ⟨hi,hb,_⟩ := D.localMap_ball a n (lt_min hr (by positivity : 0 < s/4))
    (min_le_right _ _) ((ball_subset_ball (min_le_left _ _)).trans hsub) hn
  exact ⟨hi,hb⟩

end Curvature.Harmonic.EuclideanData
