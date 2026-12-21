import Curvature.Wave.Multipliers.Constants

/-!
# Derivative bounds for an inverse coefficient

For `st:a3-linear-wave:multipliers`, the multiplication in the mixed
product rule is composition of operators. This yields the inverse formula
directly in the prescribed operator norm, including at the time faces.
-/

open Filter Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.Multipliers
open Sobolev Mixed

variable {d q : ℕ} {lam M T : ℝ} {a : Point d → Operator q}

theorem coercive_norm {A : Operator q} (hlam : 0 < lam)
    (h : ∀ v, lam * ‖v‖^2 ≤ ⟪v,A v⟫) (v : Eucl q) :
    ‖v‖ ≤ lam⁻¹ * ‖A v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  rw [← div_eq_inv_mul, le_div_iff₀ hlam]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hv)
  rw [show ‖v‖ * (‖v‖ * lam) = lam * ‖v‖^2 by ring]
  exact (h v).trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))

theorem coercive_invertible {A : Operator q} (hlam : 0 < lam)
    (h : ∀ v, lam * ‖v‖^2 ≤ ⟪v,A v⟫) : A.IsInvertible := by
  have hi : Function.Injective A := by
    intro x y he
    have hu := coercive_norm hlam h (x-y)
    rw [map_sub, he, sub_self, norm_zero, mul_zero] at hu
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hu)
  have hs := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem inverse_norm {A : Operator q} (hlam : 0 < lam)
    (h : ∀ v, lam * ‖v‖^2 ≤ ⟪v,A v⟫) : ‖A.inverse‖ ≤ lam⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam.le) fun v => ?_
  simpa only [(coercive_invertible hlam h).self_apply_inverse] using
    coercive_norm hlam h (A.inverse v)

def inverse (a : Point d → Operator q) (p : Point d) := (a p).inverse

theorem inverse_smooth (ha : ContDiffOn ℝ ∞ a (Wave.slab T)) (hlam : 0 < lam)
    (h : ∀ p ∈ Wave.slab T, ∀ v, lam * ‖v‖^2 ≤ ⟪v,a p v⟫) :
    ContDiffOn ℝ ∞ (inverse a) (Wave.slab T) := fun p hp =>
  (coercive_invertible hlam (h p hp)).contDiffAt_map_inverse.comp_contDiffWithinAt p (ha p hp)

private theorem constant_partial (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (Wave.slab T))
    {A : Operator q} (he : ∀ p ∈ Wave.slab T, a p = A)
    {γ : MultiIndex (d+1)} (hn : γ ≠ 0) :
    ∀ p ∈ Wave.slab T, mixedPartial T γ a p = 0 := by
  induction γ using index_induction with
  | base => exact (hn rfl).elim
  | step γ i ih =>
    intro p hp
    rw [mixedPartial_step hT ha γ i hp]
    by_cases hz : γ = 0
    · rw [hz,mixedPartial_zero,fderivWithin_congr he (he p hp),fderivWithin_const_apply]
      rfl
    · have h₀ : EqOn (mixedPartial T γ a) (fun _ => 0) (Wave.slab T) := fun _ h => ih hz _ h
      rw [fderivWithin_congr h₀ (h₀ hp),fderivWithin_const_apply]
      rfl

theorem inverse_formula (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (Wave.slab T))
    (hlam : 0 < lam) (h : ∀ p ∈ Wave.slab T, ∀ v, lam * ‖v‖^2 ≤ ⟪v,a p v⟫)
    {γ : MultiIndex (d+1)} (hn : γ ≠ 0) {p : Point d} (hp : p ∈ Wave.slab T) :
    mixedPartial T γ (inverse a) p =
      -((inverse a p).comp (∑ β ∈ (subindices γ).erase 0, binomial γ β •
        (mixedPartial T β a p).comp (mixedPartial T (γ-β) (inverse a) p))) := by
  have hi := inverse_smooth ha hlam h
  have he (z) (hz : z ∈ Wave.slab T) :
      (a z).comp (inverse a z) = ContinuousLinearMap.id ℝ (Eucl q) :=
    (coercive_invertible hlam (h z hz)).self_comp_inverse
  have hz := constant_partial hT (ha.clm_comp hi) he hn p hp
  have hprod := Mixed.product_within (ContinuousLinearMap.compL ℝ (Eucl q) (Eucl q) (Eucl q))
    slabAxis (slab_uniqueDiff hT) (slab_closure hT) ha hi γ hp
  let R := ∑ β ∈ (subindices γ).erase 0, binomial γ β •
    (mixedPartial T β a p).comp (mixedPartial T (γ-β) (inverse a) p)
  have hs : (∑ β ∈ subindices γ, binomial γ β •
      (mixedPartial T β a p).comp (mixedPartial T (γ-β) (inverse a) p)) = 0 := hprod.symm.trans hz
  rw [← Finset.sum_erase_add _ _ (by simp : (0 : MultiIndex (d+1)) ∈ subindices γ),
    binomial_zero, one_smul, mixedPartial_zero, show γ - 0 = γ from funext fun _ => rfl] at hs
  have hrest : (a p).comp (mixedPartial T γ (inverse a) p) = -R :=
    eq_neg_of_add_eq_zero_right hs
  have hv := congrArg (fun B : Operator q => (a p).inverse.comp B) hrest
  rw [← ContinuousLinearMap.comp_assoc, (coercive_invertible hlam (h p hp)).inverse_comp_self,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_neg] at hv
  exact hv

/-- Uniform bound for all space-time orders at most n, with the single
prescribed M. Symmetry is unnecessary for this estimate. -/
theorem inverse_bound (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (Wave.slab T))
    (hlam : 0 < lam) (h : ∀ p ∈ Wave.slab T, ∀ v, lam * ‖v‖^2 ≤ ⟪v,a p v⟫)
    (n : ℕ) (hb : ∀ γ : MultiIndex (d+1), (∑ i, γ i) ≤ n →
      ∀ p ∈ Wave.slab T, ‖mixedPartial T γ a p‖ ≤ M) :
    ∀ γ : MultiIndex (d+1), (∑ i, γ i) ≤ n → ∀ p ∈ Wave.slab T,
      ‖mixedPartial T γ (inverse a) p‖ ≤ Q lam M n := by
  induction n with
  | zero =>
    intro γ hγ p hp
    have hz : γ = 0 := by simpa [funext_iff] using Nat.eq_zero_of_le_zero hγ
    rw [hz,mixedPartial_zero,Q]
    exact inverse_norm hlam (h p hp)
  | succ k ih =>
    have hprev := ih (fun α hα => hb α (hα.trans (Nat.le_succ k)))
    intro γ hγ p hp
    by_cases hle : (∑ i, γ i) ≤ k
    · exact (hprev γ hle p hp).trans (Q_mono hlam M (Nat.le_succ k))
    have he : (∑ i, γ i) = k+1 := by omega
    have hn : γ ≠ 0 := by rintro rfl; simp at hle
    have hm : 0 ≤ M := (norm_nonneg _).trans (hb γ hγ p hp)
    let J := inverse a
    let R (β : MultiIndex (d+1)) :=
      (mixedPartial T β a p).comp (mixedPartial T (γ-β) J p)
    have hR (β) (hβ : β ∈ (subindices γ).erase 0) : ‖R β‖ ≤ M * Q lam M k := by
      have hb' : (∑ i, β i) ≤ k+1 := (Finset.sum_le_sum
        (fun i _ => mem_subindices.mp (Finset.mem_erase.mp hβ).2 i)).trans hγ
      have hh := degree_sub_lt hβ
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hb β hb' p hp) (hprev (γ-β) (by omega) p hp) (norm_nonneg _) hm)
    have hs : ‖∑ β ∈ (subindices γ).erase 0, binomial γ β • R β‖ ≤
        (2^(k+1)-1) * (M * Q lam M k) := by
      refine (norm_sum_le _ _).trans ?_
      rw [← he, ← nonzero_binomial, Finset.sum_mul]
      exact Finset.sum_le_sum fun β hβ => norm_nsmul_le.trans
        (mul_le_mul_of_nonneg_left (hR β hβ) (Nat.cast_nonneg _))
    rw [inverse_formula hT ha hlam h hn hp, norm_neg]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (inverse_norm hlam (h p hp)) hs (norm_nonneg _)
        (inv_nonneg.mpr hlam.le)).trans ?_)
    rw [Q]
    calc
      _ = Q lam M k * (lam⁻¹ * (2^(k+1)-1) * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Q_pos hlam M k).le

theorem bound_through {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hb : BoundedMixed T f) (n : ℕ) :
    ∃ M : ℝ, ∀ γ : MultiIndex (d+1), (∑ i, γ i) ≤ n →
      ∀ p ∈ Wave.slab T, ‖mixedPartial T γ f p‖ ≤ M := by
  let c (β : SpatialIndex (d+1) n) := (hb β.val).choose
  obtain ⟨M,hM⟩ := Finite.bddAbove_range c
  refine ⟨M, ?_⟩
  intro β hβ p hp
  let i : SpatialIndex (d+1) n := ⟨β,mem_indices.mpr hβ⟩
  have hc : c i ≤ M := hM (mem_range_self i)
  exact ((hb β).choose_spec p hp).trans hc

theorem inverse_boundedMixed (hT : 0 < T) (ha : ContDiffOn ℝ ∞ a (Wave.slab T))
    (hlam : 0 < lam) (h : ∀ p ∈ Wave.slab T, ∀ v, lam * ‖v‖^2 ≤ ⟪v,a p v⟫)
    (hb : BoundedMixed T a) : BoundedMixed T (inverse a) := by
  intro γ
  let n := ∑ i, γ i
  obtain ⟨M,hM⟩ := bound_through hb n
  exact ⟨Q lam M n, inverse_bound hT ha hlam h n hM γ le_rfl⟩

end Curvature.Wave.Multipliers
