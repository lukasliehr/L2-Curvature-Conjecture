import Curvature.Wave.Commuted.Partial
import Curvature.Wave.Multipliers.Operator

/-!
# Differentiating a projected symmetric system

For `st:a3-linear-wave:support-independent`, separate the term where
no derivative hits a coefficient from the weak Leibniz expansion. The
outer projection acts on both spatial and lower order terms, while
the multiplication by the time coefficient remains unprojected.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.Commuted
open Sobolev Mixed
open Multipliers (Field coefficient mulH partialSlot partialSlot_bound partialSlot_weak)

variable {d q m : ℕ} {α β : MultiIndex d}

/-- For β ≤ α, the part of the expansion with β derivatives on
coefficients. The binomial coefficient is inserted in the sum below. -/
def term (P : Cutoff) (m : ℕ) (A₀ : Field d m q) (A : Fin d → Field d m q) (B : Field d m q)
    (U : H d q ↑(m+1:ℕ)) (V : H d q m) (α β : MultiIndex d) : L d q :=
  let Z := P.H ↑(m+1:ℕ) U
  multiply (coefficient A₀ β) (partialSlot m (α-β) V) +
    P.L ((∑ j, multiply (coefficient (A j) β) (partialSlot m (α-β) (spatialPartial m j Z))) +
      multiply (coefficient B β)
        (partialSlot m (α-β) (lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) Z)))

def remainder (P : Cutoff) (m : ℕ) (A₀ : Field d m q) (A : Fin d → Field d m q)
    (B : Field d m q) (U : H d q ↑(m+1:ℕ)) (V : H d q m) (α : MultiIndex d) : L d q :=
  -(∑ β ∈ (subindices α).erase 0, (binomial α β : ℝ) • term P m A₀ A B U V α β)

variable (P : Cutoff) (A₀ : Field d m q) (A : Fin d → Field d m q) (B : Field d m q)
    (U : H d q ↑(m+1:ℕ)) (V F : H d q m)

set_option maxHeartbeats 600000 in
theorem expansion (ha : α ∈ indices d m) :
    partialSlot m α (mulH m A₀ V + P.H m
      ((∑ j, mulH m (A j) (spatialPartial m j (P.H ↑(m+1:ℕ) U))) +
        mulH m B (lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) (P.H ↑(m+1:ℕ) U)))) =
      ∑ β ∈ subindices α, (binomial α β : ℝ) • term P m A₀ A B U V α β := by
  rw [map_add,partialSlot_cutoff P ha,map_add,map_sum]
  simp only [Multipliers.product_rule _ ha,term,map_add,map_sum,map_smul,smul_add,
    Finset.smul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := subindices α)]

theorem term_zero (ha : α ∈ indices d m) :
    term P m A₀ A B U V α 0 =
      multiply (coefficient A₀ 0) (partialSlot m α V) +
        P.L ((∑ j, multiply (coefficient (A j) 0) (weakD j (P.H 1 (partialH1 m α U)))) +
          multiply (coefficient B 0) (value (P.H 1 (partialH1 m α U)))) := by
  simp only [term,show α - 0 = α by ext i; simp,partialSlot_spatial ha,← value_partialH1 ha,partialH1_cutoff P ha]

set_option maxHeartbeats 600000 in
theorem equation (ha : α ∈ indices d m)
    (he : mulH m A₀ V + P.H m
      ((∑ j, mulH m (A j) (spatialPartial m j (P.H ↑(m+1:ℕ) U))) +
        mulH m B (lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) (P.H ↑(m+1:ℕ) U))) = F) :
    multiply (coefficient A₀ 0) (partialSlot m α V) +
      P.L (∑ j, multiply (coefficient (A j) 0) (weakD j (P.H 1 (partialH1 m α U)))) =
    partialSlot m α F + remainder P m A₀ A B U V α -
      P.L (multiply (coefficient B 0) (value (P.H 1 (partialH1 m α U)))) := by
  rw [← he,expansion P A₀ A B U V ha,
    ← Finset.add_sum_erase (subindices α) _ (by simp : (0 : MultiIndex d) ∈ subindices α),
    binomial_zero,Nat.cast_one,one_smul,term_zero P A₀ A B U V ha,map_add,remainder]
  abel

end Curvature.Wave.Commuted
