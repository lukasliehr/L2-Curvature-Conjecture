import Curvature.Wave.Coefficients
import Curvature.Wave.Multipliers

/-!
# The inverse leading coefficient at each spatial order

For `st:a3-linear-wave:support-independent`, use the coefficient tuple's
single mixed bound Mₛ for every lower-order inverse estimate. The inverse
acts on the whole Sobolev space independently of the cutoff.
-/

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.System.Bounded
open Sobolev Mixed Multipliers

variable {d q m s : ℕ} {S : System d q} {T lam Λ t : ℝ} (h : S.Bounded T lam Λ)

def inv₀ (m : ℕ) (t : ℝ) : Field d m q :=
  (inverse_boundedMixed h.time h.A₀_smooth h.positive (fun p hp v => (h.coercive p hp v).1)
    h.A₀_bounded).curve h.time
      (inverse_smooth h.A₀_smooth h.positive (fun p hp v => (h.coercive p hp v).1)) m 0 t

theorem inv₀_bound (hm : m ≤ s) (ht : t ∈ Icc 0 T) :
    ‖h.inv₀ m t‖ ≤ Q lam (S.M T s) m := by
  have hc : ∀ p ∈ slab T, ∀ v, lam * ‖v‖^2 ≤ ⟪v,S.A₀ p v⟫ :=
    fun p hp v => (h.coercive p hp v).1
  have hb : ∀ γ : MultiIndex (d+1), (∑ i, γ i) ≤ m →
      ∀ p ∈ slab T, ‖mixedPartial T γ S.A₀ p‖ ≤ S.M T s :=
    fun _ hγ _ hp => h.mixed_le (some none) (mem_indices.mpr (hγ.trans hm)) hp
  apply ((inverse_boundedMixed h.time h.A₀_smooth h.positive hc h.A₀_bounded).curve_norm_le h.time
    (inverse_smooth h.A₀_smooth h.positive hc) m 0 ht).mpr
  intro α x
  exact inverse_bound h.time h.A₀_smooth h.positive hc m hb _
    (by rw [mixedIndex_sum,zero_add]; exact mem_indices.mp α.property) (t,x) ht

theorem inv₀_cancel (m : ℕ) (ht : t ∈ Icc 0 T) (u : H d q m) :
    mulH m (h.inv₀ m t) (mulH m (h.a₀ m t) u) = u := by
  apply mulH_cancel
  intro x v
  rw [inv₀,a₀,BoundedMixed.field_zero _ _ _ _ ht,BoundedMixed.field_zero _ _ _ _ ht]
  exact (coercive_invertible h.positive (fun v => (h.coercive (t,x) ht v).1)).inverse_apply_self v

end Curvature.Wave.System.Bounded
