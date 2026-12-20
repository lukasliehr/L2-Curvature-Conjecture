import Curvature.Harmonic.Realization.Prelimit

/-!
# Realizations of labelled chart distances

`st:fd019-2:distances`. The limit space is a separate parameter, so
the same space and charts remain valid under any further subsequence.
The chart maps are used only on the indicated open ball.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

universe u v w
local notation "I" => 𝓘(ℝ, X)

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}

/-- A distance realization with uniform convergence on every chart pair. -/
structure Realization (S : Samples hg p r₀ ε A) (Y : Type w) [MetricSpace Y] where
  F : A → X → Y
  bilip : ∀ a, ∀ y ∈ ball 0 (2 * (r₀/10)), ∀ z ∈ ball 0 (2 * (r₀/10)),
    dist y z / (2 * Real.sqrt (Real.exp ε)) ≤ dist (F a y) (F a z) ∧
    dist (F a y) (F a z) ≤ Real.sqrt (Real.exp ε) * dist y z
  cover : ∀ x : Y, ∃ a y, y ∈ ball 0 (2 * (r₀/10)) ∧ F a y = x
  uniform : ∀ a b, TendstoUniformlyOn (S.pair a b) (fun yz => dist (F a yz.1) (F b yz.2))
    atTop (ball 0 (2 * (r₀/10)) ×ˢ ball 0 (2 * (r₀/10)))

namespace Realization

variable {S : Samples hg p r₀ ε A} {Y : Type w} [MetricSpace Y] (R : Realization S Y)

def pX : Y := R.F S.labels.base 0

def subsequence {i : ℕ → ℕ} (hi : StrictMono i) : Realization (S.subsequence hi) Y where
  F := R.F
  bilip := R.bilip
  cover := R.cover
  uniform a b := by
    rw [S.subsequence_pair hi]
    exact (R.uniform a b).seq_tendstoUniformlyOn i hi.tendsto_atTop

@[simp] theorem subsequence_F {i : ℕ → ℕ} (hi : StrictMono i) : (R.subsequence hi).F = R.F := rfl

@[simp] theorem subsequence_pX {i : ℕ → ℕ} (hi : StrictMono i) : (R.subsequence hi).pX = R.pX := rfl

theorem pair_tendsto (a b : A) {y z : X} (hy : y ∈ ball 0 (2 * (r₀/10)))
    (hz : z ∈ ball 0 (2 * (r₀/10))) :
    Tendsto (fun j => S.pair a b j (y,z)) atTop (𝓝 (dist (R.F a y) (R.F b z))) :=
  (R.uniform a b).tendsto_at (x := (y,z)) ⟨hy,hz⟩

end Realization
end Curvature.Harmonic
