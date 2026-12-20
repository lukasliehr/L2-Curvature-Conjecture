import Curvature.Extension.Classical.Annuli
import Curvature.Extension.Classical.Data
import Curvature.Extension.Classical.Pairing

/-!
# Norms for classical constraint extension

Definition 42.1, `st:classical-extension:notation` (part08.tex lines 70–180).
`Arrays` fixes the choices, domains, matrices and translations. `Weight`,
`Words`, `Norms` and `Pairing` give the equivalent square sums, their
completed-volume interpretation and the exact comparison constants.
`Data` fixes the smooth constrained input and its finite size.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Cartesian Wᵐᵖ norm includes the order-zero term and permits
the essential supremum exponent. -/
def Wnorm (U : Region) (m : ℕ) (q : ℝ≥0∞) (u : X → E) : ℝ≥0∞ :=
  ∑ α : JetIndex m, eLpNorm (derivative U α.val u) q (vol U)

def MemW (U : Region) (m : ℕ) (q : ℝ≥0∞) (u : X → E) : Prop :=
  1 ≤ q ∧ (∀ α : JetIndex m, Sobolev.HasWeakPartial U α.val u (derivative U α.val u)) ∧
    Wnorm U m q u < ⊤

theorem Wnorm_completion (U : Region) (m : ℕ) (q : ℝ≥0∞) (u : X → E)
    (hu : MemW U m q u) :
    Wnorm U m q u = ∑ α : JetIndex m, eLpNorm (α := completed U)
      (derivative U α.val u) q (vol U).completion := by
  refine Finset.sum_congr rfl fun α _ => ?_
  exact (size_completion (Sobolev.HasWeakDeriv.target (hu.2.1 α)).aestronglyMeasurable q).symm

/-- A representative of the classical multi-index partial on a smooth patch. -/
def classicalPartial (α : Weighted.Index) (u : X → E) : X → E :=
  Sobolev.directional (Sobolev.coordinateDirections α) u

def holderSeminorm (K : Set X) (α : ℝ) (u : X → E) : ℝ≥0∞ :=
  ⨆ x ∈ K, ⨆ y ∈ K, ⨆ _ : x ≠ y, ENNReal.ofReal (‖u x - u y‖ / ‖x - y‖ ^ α)

def holderNorm (K : Set X) (m : ℕ) (α : ℝ) (u : X → E) : ℝ≥0∞ :=
  (∑ β : JetIndex m, ⨆ x ∈ K, ‖classicalPartial β.val u x‖ₑ) +
    ∑ β : JetIndex m with degree β.val = m, holderSeminorm K α (classicalPartial β.val u)

def MemHolder (K : Set X) (m : ℕ) (α : ℝ) (u : X → E) : Prop :=
  IsCompact K ∧ (∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ m u U) ∧
    holderNorm K m α u < ⊤

theorem holderNorm_empty (m : ℕ) (α : ℝ) (u : X → E) : holderNorm ∅ m α u = 0 := by
  simp [holderNorm, holderSeminorm]

omit [NormedSpace ℝ E] in
theorem holderSeminorm_singleton (x : X) (α : ℝ) (u : X → E) :
    holderSeminorm {x} α u = 0 := by simp [holderSeminorm]

/-- The three comparisons in the definition with their original constants. -/
theorem norm_comparisons (U : Region) (s : ℕ) (ν : ℝ) (f : X → E) :
    (multiNorm U s ν f ≤ sumNorm U s ν f ∧
      sumNorm U s ν f ≤ ENNReal.ofReal (Real.sqrt (Fintype.card (JetIndex s))) *
        multiNorm U s ν f) ∧
    (multiNorm U s ν f ≤ orderedNorm U s ν f ∧
      orderedNorm U s ν f ≤ ENNReal.ofReal (Real.sqrt s.factorial) * multiNorm U s ν f) ∧
    (Mem U s ν f ↔ MemWeighted U s ν f) :=
  ⟨sum_comparison _ _ _ _, ordered_comparison _ _ _ _, mem_iff⟩

end Curvature.Extension.Classical
