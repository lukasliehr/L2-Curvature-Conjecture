import Curvature.Wave.Commuted.Bounds
import Curvature.Wave.Commuted.Continuity
import Curvature.Wave.Equation

/-!
# The differentiated Euclidean equation

Lemma 18.25 (`st:a3-linear-wave:support-independent`). The finite
commutator and all the differentiated equations are in physical L².
Only the within-slab coefficient bounds and the lower Sobolev norms
enter the estimate, with the same constants for either projection.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave
open Sobolev
open Multipliers (partialSlot)
open Commuted (partialH1 remainder)

variable {d q m : ℕ} {S : System d q} {T lam Λ t : ℝ} {α : MultiIndex d}

theorem BoundedMixed.coefficient_curve {A : Point d → Operator q}
    (h : BoundedMixed T A) (hT : 0 < T) (hA : ContDiffOn ℝ ∞ A (slab T))
    (ht : t ∈ Icc 0 T) (ha : α ∈ indices d m) (x : Eucl d) :
    Multipliers.coefficient (h.curve hT hA m 0 t) α x =
      mixedPartial T (mixedIndex 0 α) A (t,x) := by
  rw [Multipliers.coefficient,dif_pos ha]
  exact h.curve_apply hT hA m 0 ht ⟨α,ha⟩ x

namespace System.Bounded

variable (h : S.Bounded T lam Λ)

abbrev commutator (P : Cutoff) (m : ℕ) (t : ℝ) (U : H d q ↑(m+1 : ℕ))
    (V : H d q m) (α : MultiIndex d) : L d q :=
  remainder P m (h.a₀ m t) (fun j => h.a j m t) (h.b m t) U V α

theorem commuted {P : Cutoff} {U : H d q ↑(m+1 : ℕ)} {V F : H d q m}
    (ha : α ∈ indices d m) (he : h.solves P m t U V F) :
    multiply (Multipliers.coefficient (h.a₀ m t) 0) (partialSlot m α V) +
      P.L (∑ j, multiply (Multipliers.coefficient (h.a j m t) 0)
        (weakD j (P.H 1 (partialH1 m α U)))) =
    partialSlot m α F + h.commutator P m t U V α -
      P.L (multiply (Multipliers.coefficient (h.b m t) 0) (value (P.H 1 (partialH1 m α U)))) :=
  Commuted.equation P (h.a₀ m t) (fun j => h.a j m t) (h.b m t) U V F ha
    ((h.solves_iff _ _ _ _ _ _).mp he)

theorem commutator_bound (P : Cutoff) (U : H d q ↑(m+1 : ℕ)) (V : H d q m)
    (ht : t ∈ Icc 0 T) (ha : α ∈ indices d m) :
    ‖h.commutator P m t U V α‖ ≤ 2 ^ (∑ i, α i) * S.M T m *
      (‖lower (Nat.cast_le.mpr (Nat.sub_le m 1)) V‖ +
        ((d:ℝ)+1) * ‖lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) U‖) :=
  Commuted.remainder_bound P U V (h.a₀_bound le_rfl ht) (fun j => h.a_bound j le_rfl ht)
    (h.b_bound le_rfl ht) ha

variable {U : ℝ → H d q ↑(m+1:ℕ)} {V F : ℝ → H d q m}

theorem commutator_continuous (P : Cutoff) (hU : ContinuousOn U (Icc 0 T))
    (hV : ContinuousOn V (Icc 0 T)) (α : MultiIndex d) :
    ContinuousOn (fun t => h.commutator P m t (U t) (V t) α) (Icc 0 T) :=
  Commuted.remainder_continuous P
    (h.A₀_bounded.curve_continuous h.time h.A₀_smooth m 0)
    (fun j => (h.A_bounded j).curve_continuous h.time (h.A_smooth j) m 0)
    (h.B_bounded.curve_continuous h.time h.B_smooth m 0) hU hV α

theorem commuted_force_continuous (P : Cutoff) (hU : ContinuousOn U (Icc 0 T))
    (hV : ContinuousOn V (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T)) (α : MultiIndex d) :
    ContinuousOn (fun t => partialSlot m α (F t) + h.commutator P m t (U t) (V t) α) (Icc 0 T) :=
  ((partialSlot m α).continuous.comp_continuousOn hF).add (h.commutator_continuous P hU hV α)

end System.Bounded
end Curvature.Wave
