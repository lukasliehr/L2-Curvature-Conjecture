import Curvature.Harmonic.Samples
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Sigma

/-!
# Indexing the sampling trees by level

For `st:fd019-2:select-samples`, each positive level n+1 introduces a
finite set of new words independent of the manifold. The extra base
label is shared. The threshold is chosen simultaneously for the whole
level and all subsequent manifolds.
-/

open Filter
noncomputable section

namespace Curvature.Harmonic.Selection

theorem thresholds {L : ℕ → ℝ} (ht : Tendsto L atTop atTop) (r₀ : ℝ) :
    ∃ k : ℕ → ℕ, Monotone k ∧ ∀ n j, k n ≤ j → (n:ℝ) + 1 + r₀ ≤ L j := by
  classical
  have h (n : ℕ) := eventually_atTop.1 (ht.eventually (eventually_ge_atTop ((n:ℝ) + 1 + r₀)))
  refine ⟨fun n => Nat.find (h n),?_,fun n => Nat.find_spec (h n)⟩
  intro m n hmn
  refine Nat.find_min' (h m) (fun j hj => le_trans ?_ (Nat.find_spec (h n) j hj))
  exact add_le_add_left (add_le_add_left (Nat.cast_le.mpr hmn) 1) r₀

variable (W : ℕ → Type*) [∀ n, Fintype (W n)] {k : ℕ → ℕ}

abbrev Index (W : ℕ → Type*) := Option (Σ n, W n)

def birth : Index W → ℕ
  | none => 0
  | some a => a.1

def level (n : ℕ) : Finset (Index W) :=
  Finset.insertNone ((Finset.range (n+1)).sigma fun i => (Finset.univ : Finset (W i)))

theorem mem_level {n : ℕ} {a : Index W} : a ∈ level W n ↔ birth W a ≤ n := by
  rcases a with _ | ⟨i,w⟩
  · exact iff_of_true Finset.none_mem_insertNone (Nat.zero_le n)
  · simp [level,birth]

def labels (hk : Monotone k) : Labels (Index W) where
  level := level W
  nested := fun _ _ h _ ha => (mem_level W).mpr (((mem_level W).mp ha).trans h)
  exhaustive := fun a => ⟨birth W a,(mem_level W).mpr le_rfl⟩
  base := none
  first := Finset.none_mem_insertNone
  threshold := k
  increasing := hk

theorem start (hk : Monotone k) (a : Index W) : (labels W hk).start a = k (birth W a) := by
  have hl := (mem_level W).mp ((labels W hk).at_first a)
  exact le_antisymm ((labels W hk).start_le ((mem_level W).mpr le_rfl)) (hk hl)

end Curvature.Harmonic.Selection
