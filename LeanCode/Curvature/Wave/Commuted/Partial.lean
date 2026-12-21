import Curvature.Wave.Multipliers.Expansion
import Curvature.Wave.FrequencyCutoff

/-!
# Derivatives used in the commuted energy

For `st:a3-linear-wave:support-independent`, realize each derivative as
an H¹ class and its time derivative as a physical L² class. The
commutation with a spatial derivative uses the scalar Fourier symbols.
No spatial support hypothesis is imposed.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave.Commuted
open Sobolev
open Multipliers (partialSlot partialSlot_bound partialSlot_weak)

variable {d q m k : ℕ} {α : MultiIndex d}

private theorem unique_partial {u v w : L d q} (hv : HasWeakPartial ⊤ α u v)
    (hw : HasWeakPartial ⊤ α u w) : v = w := by
  apply Lp.ext
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using hv.unique hw

theorem partialSlot_lower (h : k ≤ m) (ha : α ∈ indices d k) (u : H d q m) :
    partialSlot k α (lower (Nat.cast_le.mpr h) u) = partialSlot m α u := by
  have hh := partialSlot_weak ha (lower (Nat.cast_le.mpr h) u)
  rw [physical,physical_lower] at hh
  exact unique_partial hh (partialSlot_weak (mem_indices.mpr ((mem_indices.mp ha).trans h)) u)

theorem partialSlot_cutoff (P : Cutoff) (ha : α ∈ indices d m) (u : H d q m) :
    partialSlot m α (P.H m u) = P.L (partialSlot m α u) := by
  have hh := partialSlot_weak ha (P.H m u)
  rw [physical,P.physical] at hh
  exact unique_partial hh (P.weak_partial (partialSlot_weak ha u))

/-- The order s+1 realization of ∂^α U as an H¹ class. Invalid
indices give the zero map so that the family can be indexed by all α. -/
def partialH1 (m : ℕ) (α : MultiIndex d) {q : ℕ} :
    H d q ↑(m+1 : ℕ) →L[ℝ] H d q 1 :=
  if ha : α ∈ indices d m then
    (lower (r := 1) (s := ↑(m+1 : ℕ) - ((∑ i, α i : ℕ) : ℝ))
      (by have he : ((∑ i, α i : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr (mem_indices.mp ha)
          rw [Nat.cast_add,Nat.cast_one]; linarith)).comp (derivativeOp ↑(m+1 : ℕ) α)
  else 0

theorem partialH1_weak (ha : α ∈ indices d m) (u : H d q ↑(m+1 : ℕ)) :
    HasWeakPartial ⊤ α (physical (m+1) u) (value (partialH1 m α u)) := by
  rw [partialH1,dif_pos ha,ContinuousLinearMap.comp_apply,value,physical_lower]
  exact derivativeOp_weak _ _ _ _

theorem value_partialH1 (ha : α ∈ indices d m) (u : H d q ↑(m+1 : ℕ)) :
    value (partialH1 m α u) =
      partialSlot m α (lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) u) := by
  rw [partialSlot_lower (Nat.le_succ m) ha]
  exact unique_partial (partialH1_weak ha u)
    (partialSlot_weak (mem_indices.mpr ((mem_indices.mp ha).trans (Nat.le_succ _))) u)

theorem partialH1_cutoff (P : Cutoff) (ha : α ∈ indices d m) (u : H d q ↑(m+1 : ℕ)) :
    partialH1 m α (P.H ↑(m+1:ℕ) u) = P.H 1 (partialH1 m α u) := by
  apply Hs.realPhysical_injective zero_le_one
  have he := partialH1_weak ha (P.H ↑(m+1:ℕ) u)
  rw [physical,P.physical] at he
  rw [P.physical]
  exact unique_partial he (P.weak_partial (partialH1_weak ha u))

theorem partialSlot_spatial (ha : α ∈ indices d m) (j : Fin d)
    (u : H d q ↑(m+1 : ℕ)) :
    partialSlot m α (spatialPartial m j u) = weakD j (partialH1 m α u) := by
  have h₁ := (real_weakPartial_fourier α _ _).mp (partialSlot_weak ha (spatialPartial m j u))
  have h₂ := (real_weak_coordinate_fourier j _ _).mp (spatialPartial_weak m j u)
  have h₃ := (real_weak_coordinate_fourier j _ _).mp (weakD_spec j (partialH1 m α u))
  have h₄ := (real_weakPartial_fourier α _ _).mp (partialH1_weak ha u)
  apply embedL2_injective
  apply (Lp.fourierTransformₗᵢ (Domain d) (Complexified (Eucl q))).injective
  apply Lp.ext
  refine h₁.trans (EventuallyEq.trans ?_ h₃.symm)
  filter_upwards [h₂,h₄] with ξ h₂' h₄'
  rw [h₂',h₄',smul_comm (multiSymbol α ξ),smul_comm (multiSymbol α ξ)]

/-- A strictly lower-order commutator term only needs the Hᵐ norm of u. -/
theorem partialH1_lower_bound (ha : (∑ i, α i) < m) (u : H d q ↑(m+1 : ℕ)) :
    ‖partialH1 m α u‖ ≤ ‖lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) u‖ := by
  let v := lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) u
  have hn : 1 ≤ (m : ℝ) - ((∑ i, α i : ℕ) : ℝ) := by
    have hh : ((∑ i, α i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast ha
    linarith
  have he : partialH1 m α u = lower hn (derivativeOp m α v) := by
    apply Hs.realPhysical_injective zero_le_one
    rw [physical_lower]
    have hh := partialH1_weak (mem_indices.mpr ha.le) u
    have hg := derivativeOp_weak (Nat.cast_nonneg m) α (zero_le_one.trans hn) v
    unfold v at hg
    rw [physical_lower] at hg
    exact unique_partial hh hg
  rw [he]
  exact (lower_bound _ _).trans (derivativeOp_bound _ _)

theorem partialH1_time {I : Set ℝ} {t : ℝ} {u : ℝ → H d q ↑(m+1:ℕ)} {v : H d q m}
    (ha : α ∈ indices d m)
    (hd : HasDerivWithinAt (fun r => lower (by simp : (m:ℝ) ≤ ↑(m+1:ℕ)) (u r)) v I t) :
    HasDerivWithinAt (fun r => value (partialH1 m α (u r))) (partialSlot m α v) I t := by
  simp_rw [value_partialH1 ha]
  exact (partialSlot m α).hasFDerivAt.comp_hasDerivWithinAt t hd

end Curvature.Wave.Commuted
