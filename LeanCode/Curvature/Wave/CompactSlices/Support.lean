import Curvature.Wave.CompactSlices.Embedding

/-!
# Lifting a fixed support into an integer Sobolev space

The norm estimate is uniform over fields supported in the same compact
set. The resulting bounded linear map preserves within-time derivatives.

See `st:fe020-3:compact-slices`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Wave
open Sobolev

variable {d q m : ℕ} {K : Set (Eucl d)} {a : Point d → Eucl q} {T t : ℝ}

/-- Spatial support remains fixed through all within-time derivatives. -/
theorem timePartial_zero_off (hz : ∀ t ∈ Icc 0 T, ∀ x ∉ K, a (t,x) = 0)
    (k : ℕ) (ht : t ∈ Icc 0 T) (x : Eucl d) (hx : x ∉ K) : timePartial T k a (t,x) = 0 := by
  have he : EqOn (fun s => a (s,x)) 0 (Icc 0 T) := fun s hs => hz s hs x hx
  exact (iteratedDerivWithin_congr (n := k) he ht).trans (by simp)

theorem boundedMixed_of_support (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (slab T))
    (hK : IsCompact K) (hz : ∀ t ∈ Icc 0 T, ∀ x ∉ K, a (t,x) = 0) : BoundedMixed T a := by
  intro γ
  have hi : Icc 0 T ×ˢ K ⊆ slab T := fun _ h => h.1
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((smooth_mixedPartial hT ha γ).continuousOn.mono hi)
  refine ⟨max M 0, ?_⟩
  rintro ⟨t,x⟩ ht
  by_cases hx : x ∈ K
  · exact (hM (t,x) ⟨ht,hx⟩).trans (le_max_left _ _)
  let α : MultiIndex d := fun i => γ i.succ
  have he : γ = mixedIndex (γ 0) α := by
    funext j
    cases j using Fin.cases <;> simp [mixedIndex,α]
  rw [he, ← mixedPartial_slice hT ha _ _ ht,
    partial_zero_off hK.isClosed (smooth_slice (smooth_timePartial hT ha (γ 0)) ht)
      (timePartial_zero_off hz (γ 0) ht) α x hx, norm_zero]
  exact le_max_right _ _

namespace CompactSlices

def supported (K : Set (Eucl d)) (m q : ℕ) : Submodule ℝ (smoothBounded d m (Eucl q)) where
  carrier := {u | ∀ x ∉ K, smoothBounded.field u x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro u v hu hv x hx
    rw [smoothBounded.field_add, Pi.add_apply, hu x hx, hv x hx, add_zero]
  smul_mem' := by
    intro c u hu x hx
    rw [smoothBounded.field_smul, Pi.smul_apply, hu x hx, smul_zero]

private def constant (K : Set (Eucl d)) (m : ℕ) : ℝ :=
  Real.sqrt (((d : ℝ)+1)^m * volume.real K * (indices d m).card)

private theorem exists_lift (hK : IsCompact K) (u : supported K m q) :
    ∃ v : H d q m, (physical m v : Eucl d → Eucl q) =ᵐ[volume] smoothBounded.field u.val ∧
      ‖v‖ ≤ constant K m * ‖u‖ := by
  obtain ⟨v,hv,hv'⟩ := compact_lift (m := m) hK
    (smoothBounded.represents u.val).1 u.property (M := fun _ => ‖u‖)
    (fun α ha x => (smoothBounded.norm_le u.val).mp le_rfl ⟨α,ha⟩ x)
  refine ⟨v,hv,le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))⟩
  rw [mul_pow, constant, Real.sq_sqrt (by positivity)]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hv'

private def lift (hK : IsCompact K) (u : supported K m q) := (exists_lift hK u).choose

private theorem lift_ae (hK : IsCompact K) (u : supported K m q) :
    (physical m (lift hK u) : Eucl d → Eucl q) =ᵐ[volume] smoothBounded.field u.val :=
  (exists_lift hK u).choose_spec.1

def toH (hK : IsCompact K) : supported K m q →L[ℝ] H d q m := by
  let F : supported K m q →ₗ[ℝ] H d q m :=
    { toFun := lift hK
      map_add' := by
        intro u v
        apply Hs.realPhysical_injective (Nat.cast_nonneg m)
        rw [map_add]
        apply Lp.ext
        exact (lift_ae hK (u+v)).trans (((lift_ae hK u).add (lift_ae hK v)).symm.trans
          (Lp.coeFn_add _ _).symm)
      map_smul' := by
        intro c u
        apply Hs.realPhysical_injective (Nat.cast_nonneg m)
        rw [map_smul]
        apply Lp.ext
        exact (lift_ae hK (c • u)).trans (((lift_ae hK u).const_smul c).symm.trans
          (Lp.coeFn_smul c _).symm) }
  exact F.mkContinuous (constant K m) fun u => (exists_lift hK u).choose_spec.2

theorem toH_ae (hK : IsCompact K) (u : supported K m q) :
    (physical m (toH hK u) : Eucl d → Eucl q) =ᵐ[volume] smoothBounded.field u.val :=
  lift_ae hK u

end CompactSlices
end Curvature.Wave
