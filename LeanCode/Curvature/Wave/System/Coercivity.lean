import Curvature.Wave.System

/-!
# Uniform coercivity on compact subcones

The version of Proposition 18.8 on a relatively open cone assumes only
pointwise positive definiteness. A compact subset has its own positive
lower bound and finite upper bound.
-/

open Metric Set
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Wave

variable {d q : ℕ} {S : System d q} {T : ℝ} {D K : Set (Point d)}

def System.PositiveAt (S : System d q) (p : Point d) : Prop :=
  ∀ ξ : Eucl q, ξ ≠ 0 → 0 < ⟪ξ, S.A₀ p ξ⟫

theorem System.CoerciveAt.positiveAt {p : Point d} {lam Λ : ℝ} (hc : S.CoerciveAt lam Λ p)
    (hl : 0 < lam) : S.PositiveAt p := by
  intro ξ hξ
  exact (mul_pos hl (sq_pos_of_pos (norm_pos_iff.mpr hξ))).trans_le (hc ξ).1

theorem System.coerciveAt_of_unit {p : Point d} {lam Λ : ℝ}
    (h : ∀ ξ : Eucl q, ‖ξ‖ = 1 → lam ≤ ⟪ξ, S.A₀ p ξ⟫ ∧ ⟪ξ, S.A₀ p ξ⟫ ≤ Λ) :
    S.CoerciveAt lam Λ p := by
  intro ξ
  by_cases hz : ξ = 0
  · simp [hz]
  let η := ‖ξ‖⁻¹ • ξ
  have hp := norm_pos_iff.mpr hz
  have hη : ‖η‖ = 1 := by
    rw [show η = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have hscale : ‖ξ‖ • η = ξ := smul_inv_smul₀ hp.ne' _
  have he : ⟪ξ, S.A₀ p ξ⟫ = ⟪η, S.A₀ p η⟫ * ‖ξ‖ ^ 2 := by
    conv_lhs => rw [← hscale, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right (h η hη).1 (sq_nonneg _),
    mul_le_mul_of_nonneg_right (h η hη).2 (sq_nonneg _)⟩

theorem System.RegularOn.uniform_coercivity (hS : S.RegularOn T D)
    (hK : IsCompact K) (hn : K.Nonempty) (hD : K ⊆ D)
    (hpos : ∀ p ∈ K, S.PositiveAt p) :
    ∃ lam Λ, 0 < lam ∧ lam ≤ Λ ∧ ∀ p ∈ K, S.CoerciveAt lam Λ p := by
  by_cases hq : q = 0
  · subst q
    refine ⟨1, 1, zero_lt_one, le_rfl, fun p _ ξ => ?_⟩
    rw [Subsingleton.elim ξ 0]
    simp
  letI : NeZero q := ⟨hq⟩
  let P := K ×ˢ sphere (0 : Eucl q) 1
  let f (z : Point d × Eucl q) : ℝ := ⟪z.2, S.A₀ z.1 z.2⟫
  have hc : IsCompact P := hK.prod (isCompact_sphere _ _)
  have he : P.Nonempty := hn.prod (NormedSpace.sphere_nonempty.mpr zero_le_one)
  have hA : ContinuousOn (fun z : Point d × Eucl q => S.A₀ z.1) P :=
    hS.A₀_reg.cont.comp continuous_fst.continuousOn (fun _ hz => hD hz.1)
  have hf : ContinuousOn f P :=
    continuous_snd.continuousOn.inner (𝕜 := ℝ) (hA.clm_apply continuous_snd.continuousOn)
  obtain ⟨m, hm, hlo⟩ := hc.exists_isMinOn he hf
  obtain ⟨n, hn', hhi⟩ := hc.exists_isMaxOn he hf
  have hne : m.2 ≠ 0 := ne_zero_of_mem_unit_sphere ⟨m.2, hm.2⟩
  refine ⟨f m, f n, hpos _ hm.1 _ hne, hlo hn', fun p hp => ?_⟩
  apply System.coerciveAt_of_unit
  intro ξ hξ
  have hz : (p, ξ) ∈ P := ⟨hp, mem_sphere_zero_iff_norm.mpr hξ⟩
  exact ⟨hlo hz, hhi hz⟩

end Curvature.Wave
