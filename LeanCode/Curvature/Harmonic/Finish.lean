import Curvature.Harmonic.Finish.Solve

/-!
# Harmonic coordinates from a metric close to the identity

Lemma 17.61 (`st:fd019-3:finish-chart`). Both the initial chart and
the geometric assumptions may hold only eventually. All corrections
are obtained at the given tolerance, which is fixed before the tail.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic
open Finish
local notation "I" => 𝓘(ℝ, X)

variable {M : ℕ → Type*} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, T2Space (M j)]
    {g : ∀ j, BilinearField I (M j)} (hg : ∀ j, IsRiemannian I (g j))
    (p : ∀ j, M j) {ε : ℝ}

/-- The limit in the extended norm already implies finiteness on a tail. -/
theorem finish_chart (hε : ε ∈ Ioc (0:ℝ) LimitNotation.ε₁)
    (x : ∀ n : ℕ, OpenPartialHomeomorph (M n) X)
    (hx : ∀ᶠ n in atTop, x n ∈ maximalAtlas I ∞ (M n) ∧ p n ∈ (x n).source ∧
      x n (p n) = 0 ∧ (x n).target = ball 0 4)
    (ht : Tendsto (fun n => beta (metricMatrix (x n) (g n))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ z, IsHarmonicChart (hg n) (p n) (5/2) ε z := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx
  let G := fun n => metricMatrix (x (N+n)) (g (N+n))
  have hn (n) := hN (N+n) (Nat.le_add_right _ _)
  have hs (n) : ContDiffOn ℝ ∞ (G n) (ball 0 4) :=
    (smooth_metricMatrix (hg _) (hn n).1).mono (hn n).2.2.2.symm.subset
  have hm (n) (y) (hy : y ∈ ball (0 : X) 4) : (G n y).IsSymm :=
    (metricMatrix_two (hg _) (hn n).1).symm y ((hn n).2.2.2.symm.subset hy)
  have hβ : Tendsto (fun n => beta (G n)) atTop (𝓝 0) :=
    ht.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id)
  have h : ∀ᶠ n in atTop, ∃ z, IsHarmonicChart (hg (N+n)) (p (N+n)) (5/2) ε z := by
    filter_upwards [solve hs hm hβ (threshold_pos hε.1),
      hβ.eventually_le_const (by positivity : (0:ℝ≥0∞) < ENNReal.ofReal (1/6))] with n hc hb
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hn n
    have hin := ball_subset_three (hg _) h₁ h₂ h₃ h₄ hb
    obtain ⟨Y,ψ,hY,hy,hdiv,hψ,he,hi,hb'⟩ := hc
    obtain ⟨χ,hχ,hsub,he',hi'⟩ := restrict_chart (hg _) h₄ hin hψ he hi
    exact harmonic_chart (hg _) h₁ h₂ h₃ h₄ hin hε hY.contDiffOn hy hdiv hχ hsub he' hi'
      (hb' χ hsub he' hi')
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N+K,fun n hle => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  exact hK k (by omega)

end Curvature.Harmonic
