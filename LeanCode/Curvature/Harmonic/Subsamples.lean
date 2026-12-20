import Curvature.Harmonic.ChartBounds

/-!
# Restricting the sample family to a subsequence

Part 3, `st:fd019-2:realize` and `st:fd019-2:metric-limits`. The finite
level sets and their labels are unchanged. Each new threshold is the
first retained index reaching the old threshold. In particular every
retained chart is available exactly when its original chart is.
-/

open Filter Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

namespace Labels

variable {A : Type*} (L : Labels A) {i : ℕ → ℕ} (hi : StrictMono i)

private theorem attained (n : ℕ) (hi : StrictMono i) : ∃ j, L.threshold n ≤ i j :=
  ⟨L.threshold n, hi.le_apply⟩

def subsequence (hi : StrictMono i) : Labels A where
  level := L.level
  nested := L.nested
  exhaustive := L.exhaustive
  base := L.base
  first := L.first
  threshold n := Nat.find (L.attained n hi)
  increasing := fun a b hab => Nat.find_min' (L.attained a hi)
    ((L.increasing hab).trans (Nat.find_spec (L.attained b hi)))

@[simp] theorem subsequence_level (n : ℕ) : (L.subsequence hi).level n = L.level n := rfl
@[simp] theorem subsequence_base : (L.subsequence hi).base = L.base := rfl
@[simp] theorem subsequence_firstLevel (a : A) :
    (L.subsequence hi).firstLevel a = L.firstLevel a := rfl

theorem threshold_subsequence_le_iff {n j : ℕ} :
    (L.subsequence hi).threshold n ≤ j ↔ L.threshold n ≤ i j :=
  ⟨fun h => (Nat.find_spec (L.attained n hi)).trans (hi.monotone h),
    Nat.find_min' (L.attained n hi)⟩

theorem start_subsequence_le_iff {a : A} {j : ℕ} :
    (L.subsequence hi).start a ≤ j ↔ L.start a ≤ i j :=
  L.threshold_subsequence_le_iff hi

theorem threshold_subsequence_min (n : ℕ) :
    IsLeast {j | L.threshold n ≤ i j} ((L.subsequence hi).threshold n) :=
  ⟨(L.threshold_subsequence_le_iff hi).mp le_rfl,
    fun _ hj => (L.threshold_subsequence_le_iff hi).mpr hj⟩

end Labels

namespace Samples

local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}
    (S : Samples hg p r₀ ε A) {i : ℕ → ℕ} (hi : StrictMono i)

theorem start_le_of_subsequence {a : A} {j : ℕ}
    (h : (S.labels.subsequence hi).start a ≤ j) : S.labels.start a ≤ i j :=
  (S.labels.start_subsequence_le_iff hi).mp h

theorem threshold_le_of_subsequence {n j : ℕ}
    (h : (S.labels.subsequence hi).threshold n ≤ j) : S.labels.threshold n ≤ i j :=
  (S.labels.threshold_subsequence_le_iff hi).mp h

def subsequence (hi : StrictMono i) :
    Samples (M := fun j => M (i j)) (g := fun j => g (i j))
      (fun j => hg (i j)) (fun j => p (i j)) r₀ ε A where
  positive := S.positive
  tolerance := S.tolerance
  labels := S.labels.subsequence hi
  point a j h := S.point a (i j) (S.start_le_of_subsequence hi h)
  chart a j h := S.chart a (i j) (S.start_le_of_subsequence hi h)
  harmonic a j h := S.harmonic a (i j) (S.start_le_of_subsequence hi h)
  buffer a j h := S.buffer a (i j) (S.start_le_of_subsequence hi h)
  base j h := S.base (i j) (S.start_le_of_subsequence hi h)
  inside n j h a ha := S.inside n (i j) (S.threshold_le_of_subsequence hi h) a ha
  cover n j h z hz := S.cover n (i j) (S.threshold_le_of_subsequence hi h) z hz

@[simp] theorem subsequence_labels : (S.subsequence hi).labels = S.labels.subsequence hi := rfl

variable (a : A) (j : ℕ) (h : (S.subsequence hi).labels.start a ≤ j)

theorem subsequence_point :
    (S.subsequence hi).point a j h = S.point a (i j) (S.start_le_of_subsequence hi h) := rfl

theorem subsequence_chart :
    (S.subsequence hi).chart a j h = S.chart a (i j) (S.start_le_of_subsequence hi h) := rfl

theorem subsequence_F :
    (S.subsequence hi).F a j h = S.F a (i j) (S.start_le_of_subsequence hi h) := rfl

theorem subsequence_G :
    (S.subsequence hi).G a j h = S.G a (i j) (S.start_le_of_subsequence hi h) := rfl

theorem subsequence_matrix :
    (S.subsequence hi).matrix a j h = S.matrix a (i j) (S.start_le_of_subsequence hi h) := rfl

end Samples
end Curvature.Harmonic
