import Curvature.Harmonic.Sample

/-!
# Labelled harmonic charts

Definition `st:fd019-2:samples`. The finite level numbered n in Lean is
the positive level n+1. A chart at label a in the j-th manifold is only
defined once j reaches the first threshold of a.
-/

open Filter Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

local notation "I" => 𝓘(ℝ, X)

def mesh (r₀ ε : ℝ) : ℝ := min (1/4) ((r₀ / 10) / (8 * Real.sqrt (Real.exp ε)))

theorem mesh_pos {r₀ : ℝ} (hr : 0 < r₀) (ε : ℝ) : 0 < mesh r₀ ε := by
  unfold mesh
  positivity

theorem mesh_small {r₀ ε : ℝ} (hr : 0 < r₀) (he : 0 < ε) : mesh r₀ ε ≤ (r₀ / 10) / 8 := by
  have hh : 1 ≤ Real.sqrt (Real.exp ε) := Real.one_le_sqrt.mpr (Real.one_le_exp he.le)
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_left (by positivity)
    (by norm_num) (by linarith))

structure Labels (A : Type*) where
  level : ℕ → Finset A
  nested : Monotone level
  exhaustive : ∀ a, ∃ n, a ∈ level n
  base : A
  first : base ∈ level 0
  threshold : ℕ → ℕ
  increasing : Monotone threshold

namespace Labels

variable {A : Type*} (L : Labels A)

open Classical in
def firstLevel (a : A) := Nat.find (L.exhaustive a)

def start (a : A) := L.threshold (L.firstLevel a)

theorem at_first (a : A) : a ∈ L.level (L.firstLevel a) := by
  classical
  exact Nat.find_spec (L.exhaustive a)

theorem start_le {n : ℕ} {a : A} (ha : a ∈ L.level n) : L.start a ≤ L.threshold n := by
  classical
  exact L.increasing (Nat.find_min' (L.exhaustive a) ha)

theorem nonempty (n : ℕ) : (L.level n).Nonempty :=
  ⟨L.base, L.nested (Nat.zero_le n) L.first⟩

include L in
theorem countable : Countable A := by
  suffices (Set.univ : Set A).Countable from countable_univ_iff.mp this
  have h : (⋃ n, (L.level n : Set A)).Countable :=
    countable_iUnion fun n => (L.level n).countable_toSet
  exact h.mono fun a _ => mem_iUnion.mpr ⟨L.firstLevel a, L.at_first a⟩

end Labels

universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}

structure Samples (hg : ∀ j, IsRiemannian I (g j)) (p : ∀ j, M j) (r₀ ε : ℝ) (A : Type v) where
  positive : 0 < r₀
  tolerance : ε ∈ Ioc (0:ℝ) (1/20)
  labels : Labels A
  point : ∀ a : A, ∀ j : ℕ, labels.start a ≤ j → M j
  chart : ∀ a : A, ∀ j : ℕ, labels.start a ≤ j → OpenPartialHomeomorph (M j) X
  harmonic : ∀ a j h, IsHarmonicChart (hg j) (point a j h) (r₀/2) ε (chart a j h)
  buffer : ∀ a j h, ball 0 (4 * (r₀/10)) ⊆ (chart a j h).target
  base : ∀ j h, point labels.base j h = p j
  inside : ∀ n j (h : labels.threshold n ≤ j) a (ha : a ∈ labels.level n),
    point a j ((labels.start_le ha).trans h) ∈ (hg j).spatialBall (p j) (n+1)
  cover : ∀ n j (h : labels.threshold n ≤ j) z,
    z ∈ (hg j).spatialBall (p j) (n+1) →
    ∃ a, ∃ ha : a ∈ labels.level n,
      (hg j).edist z (point a j ((labels.start_le ha).trans h)) < ENNReal.ofReal (mesh r₀ ε)

namespace Samples

variable (S : Samples hg p r₀ ε A) (a : A) (j : ℕ) (h : S.labels.start a ≤ j)

def F (y : ball (0 : X) (4 * (r₀/10))) : M j := (S.chart a j h).symm y

def G (y : X) := Atlas.coefficients (S.chart a j h) (g j) y

theorem F_source (y : ball (0 : X) (4 * (r₀/10))) :
    S.F a j h y ∈ (hg j).spatialBall (S.point a j h) (r₀/2) := by
  rw [← (S.harmonic a j h).source]
  exact (S.chart a j h).map_target (S.buffer a j h y.property)

theorem chart_F (y : ball (0 : X) (4 * (r₀/10))) : S.chart a j h (S.F a j h y) = y :=
  (S.chart a j h).right_inv (S.buffer a j h y.property)

end Samples
end Curvature.Harmonic
